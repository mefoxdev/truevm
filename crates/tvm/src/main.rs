//! tvm: the TrueLiSP developer kit.
#![forbid(unsafe_code)]

use std::process::ExitCode;
use truelisp::{Ty, MAIN};
use truevm::{Host, Instance, Limits, Module, Sig, Type};

const HELP: &str = "\
tvm '(+ 1 2)'                    run code given on the command line
tvm run FILE [FUNCTION ARGS..]   run a .tl or .tvm file (default: main)
tvm check FILE                   check a file and show inferred types
tvm build FILE -o OUT.tvm        compile to bytecode
tvm dis FILE                     show bytecode

options: --fuel N                instruction limit (default 100000000)

Programs may use one host function: (extern nil:print int64:x)";

fn main() -> ExitCode {
    match run(std::env::args().skip(1).collect()) {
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
        [code] if code.trim_start().starts_with('(') => {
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
    let ret = m.funcs.iter().find(|f| f.sig.name == func).map(|f| f.sig.ret);
    let args = args
        .iter()
        .map(|a| match *a {
            "true" => Ok(1),
            "false" => Ok(0),
            a => a.parse::<i64>().map_err(|_| format!("{a} is not an int64 or bool")),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let host = Host::new().grant("nil:print int64:x", |a| {
        println!("{}", a[0]);
        Ok(0)
    })?;
    let mut vm = Instance::new(m, host, limits).map_err(|e| e.to_string())?;
    let v = vm.call(func, &args).map_err(|t| format!("trap: {t}"))?;
    match ret {
        Some(Type::Bool) => println!("{} : bool", v == 1),
        Some(t @ Type::Int { .. }) => println!("{v} : {}", Ty::from_vm(t)),
        _ => {}
    }
    Ok(())
}

/// Lists functions, leaving out generated guards.
fn list(m: &Module) {
    for f in m.funcs.iter().filter(|f| !f.sig.name.contains(':')) {
        println!("{}", show(&f.sig));
    }
}

fn show(s: &Sig) -> String {
    let params: Vec<_> = s.params.iter().map(|&t| Ty::from_vm(t).to_string()).collect();
    format!("{}: ({}) -> {}", s.name, params.join(", "), Ty::from_vm(s.ret))
}
