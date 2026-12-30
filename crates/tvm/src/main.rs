//! tvm: the TrueLiSP developer kit.
#![forbid(unsafe_code)]

mod book;
mod check;
mod json;
mod lsp;
mod mcp;
mod source;

use std::process::ExitCode;
use truelisp::{Ty, MAIN};
use truevm::{Arg, Count, Elem, Host, Instance, Limits, Module, Sig, Type, Value, View};

const HELP: &str = "\
tvm '(+ 1 2)'                    run code given on the command line
tvm run FILE [FUNCTION ARGS..]   run a .tl or .tvm file (default: main)
tvm check FILE                   check a file and show inferred types
tvm build FILE -o OUT.tvm        compile to bytecode
tvm dis FILE                     show bytecode
tvm lsp                          language server for editors, on stdin and stdout
tvm mcp                          TrueMCPkit: tools for AI agents, on stdin and stdout

options: --fuel N                instruction limit (default 100000000)

Arguments: 5, true, or text for a parameter that takes str

Programs may use two host functions:
  (extern nil:print int64:x)     prints a number
  (extern nil:show str:text)     prints text";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    // Some editors add --stdio to say what is the only way here anyway.
    match args.iter().map(String::as_str).find(|a| *a != "--stdio") {
        Some("lsp") => return lsp::serve(),
        Some("mcp") => return mcp::serve(),
        _ => {}
    }
    match run(args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}

fn option(args: &mut Vec<String>, name: &str) -> Result<Option<String>, String> {
    let Some(i) = args.iter().position(|a| a == name) else { return Ok(None) };
    if i + 1 == args.len() {
        return Err(format!("{name} needs a value"));
    }
    args.remove(i);
    Ok(Some(args.remove(i)))
}

fn run(mut args: Vec<String>) -> Result<(), String> {
    let mut limits = Limits::default();
    if let Some(n) = option(&mut args, "--fuel")? {
        limits.fuel = n.parse().map_err(|_| "--fuel needs a whole number".to_string())?;
    }
    let out = option(&mut args, "-o")?;
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    match args[..] {
        [code] if code.trim_start().starts_with(['(', '"']) => {
            let m = truelisp::compile(code).map_err(|e| e.to_string())?;
            if m.funcs.iter().any(|f| f.sig.name == MAIN) {
                return exec(m, limits, MAIN, &[]);
            }
            list(&m);
            Ok(())
        }
        ["run", file] => exec(load(file)?, limits, MAIN, &[]),
        ["run", file, func, ref rest @ ..] => exec(load(file)?, limits, func, rest),
        ["check", file] => {
            list(&load(file)?);
            Ok(())
        }
        ["build", file] => {
            let out = out.ok_or("build needs -o OUT.tvm")?;
            let bytes = load(file)?.encode();
            std::fs::write(&out, &bytes).map_err(|e| format!("{out}: {e}"))?;
            println!("{out}: {} bytes", bytes.len());
            Ok(())
        }
        ["dis", file] => {
            for f in &load(file)?.funcs {
                println!("{}  ; {} registers", show(&f.sig), f.nregs);
                for (pc, op) in f.code.iter().enumerate() {
                    println!("  {pc:4}  {:<8}{:>6}{:>6}{:>6}", format!("{:?}", op.code), op.a, op.b, op.c);
                }
            }
            Ok(())
        }
        [] | ["help" | "--help" | "-h"] => {
            println!("{HELP}");
            Ok(())
        }
        _ => Err(HELP.into()),
    }
}

fn load(file: &str) -> Result<Module, String> {
    let bytes = std::fs::read(file).map_err(|e| format!("{file}: {e}"))?;
    if file.ends_with(".tvm") {
        let m = Module::decode(&bytes).map_err(|e| format!("{file}: {e}"))?;
        truevm::verify(&m).map_err(|e| format!("{file}: {e}"))?;
        return Ok(m);
    }
    let src = String::from_utf8(bytes).map_err(|_| format!("{file}: not UTF-8"))?;
    truelisp::compile(&src).map_err(|e| format!("{file}:{e}"))
}

fn exec(m: Module, limits: Limits, func: &str, args: &[&str]) -> Result<(), String> {
    let sig = m.funcs.iter().find(|f| f.sig.name == func).map(|f| f.sig.clone());
    let texts = |i: usize| sig.as_ref().is_some_and(|s| s.params.get(i).is_some_and(|&t| is_text(t)));
    let mut bytes: Vec<Vec<u8>> = args.iter().map(|a| a.as_bytes().to_vec()).collect();
    let args = args
        .iter()
        .zip(&mut bytes)
        .enumerate()
        .map(|(i, (a, bytes))| match *a {
            _ if texts(i) => Ok(Arg::from(bytes)),
            "true" => Ok(Arg::from(1)),
            "false" => Ok(Arg::from(0)),
            a => a.parse::<i64>().map(Arg::from).map_err(|_| format!("{a} is not an int64 or bool")),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let host = Host::new()
        .grant("nil:print int64:x", |a| {
            println!("{}", a[0]);
            Ok(0)
        })?
        .grant_with("nil:show str:text", |a| {
            if let [Value::Array(text)] = a {
                println!("{}", text.text());
            }
            Ok(0)
        })?;
    let mut vm = Instance::new(m, host, limits).map_err(|e| e.to_string())?;
    let v = vm.call_with(func, args).map_err(|t| format!("trap: {t}"))?;
    let Some(sig) = sig else { return Ok(()) };
    let ty = Ty::of(&sig, sig.ret);
    match sig.ret {
        Type::Nil => {}
        Type::Bool => println!("{} : bool", v == 1),
        Type::Int { .. } => println!("{v} : {ty}"),
        Type::Array { .. } => println!("{} : {ty}", array(vm.result(), is_text(sig.ret))),
        Type::Struct { id, count } => {
            let st = &sig.structs[id as usize];
            let slots: Vec<i64> = vm.result().iter().collect();
            let all: Vec<String> = slots.chunks(st.slots()).map(|s| st.show(s)).collect();
            println!("{} : {ty}", if count == Count::One { all.concat() } else { format!("[{}]", all.join(" ")) });
        }
    }
    Ok(())
}

fn is_text(t: Type) -> bool {
    matches!(t, Type::Array { of: Elem::Int { lo: 0, hi: 255 }, .. })
}

/// Bytes are shown as text if that is what they look like.
fn array(a: View, text: bool) -> String {
    let bytes = a.to_vec::<u8>().filter(|_| text);
    let text = bytes.and_then(|b| String::from_utf8(b).ok()).filter(|t| !t.contains(|c: char| c.is_control() && c != '\n' && c != '\t'));
    match text {
        Some(t) => format!("{t:?}"),
        None if a.holds_bools() => format!("{:?}", a.iter().map(|v| v == 1).collect::<Vec<_>>()),
        None => format!("{:?}", a.iter().collect::<Vec<_>>()),
    }
}

/// Lists functions, leaving out generated guards.
fn list(m: &Module) {
    for f in m.funcs.iter().filter(|f| !f.sig.name.contains(':')) {
        println!("{}", show(&f.sig));
    }
}

fn show(s: &Sig) -> String {
    let params: Vec<_> = s.params.iter().map(|&t| Ty::of(s, t).to_string()).collect();
    format!("{}: ({}) -> {}", s.name, params.join(", "), Ty::of(s, s.ret))
}
