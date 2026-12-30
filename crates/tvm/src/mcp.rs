//! TrueMCPkit, `tvm mcp`: the Model Context Protocol over stdin and stdout.
//!
//! An agent can check code, run it, ask for types and read the book. Everything
//! it needs is in the call: the server keeps nothing between calls, reads no
//! files, and code runs without any host functions.
//!
//! Since the revision of 2026-07-28 every request says which version it speaks.
//! Clients of older revisions begin with `initialize`; they are served, too.

use crate::book::{self, plain};
use crate::check::{check, fixes, Checked};
use crate::json::Json;
use crate::map;
use crate::source::{Kind, Source};
use std::collections::HashMap;
use std::io::{BufRead, Write};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::time::Duration;
use truelisp::{Error, Ty, MAIN};
use truevm::{Arg, Count, Elem, Field, Host, Instance, Item, Limits, Sig, Struct, Type};

const VERSION: &str = "2026-07-28";
/// Revisions with a handshake, the latest first.
const LEGACY: &[&str] = &["2025-11-25", "2025-06-18", "2025-03-26", "2024-11-05"];

const BAD_JSON: i64 = -32700;
const BAD_REQUEST: i64 = -32600;
const NO_METHOD: i64 = -32601;
const BAD_PARAMS: i64 = -32602;
const OTHER_VERSION: i64 = -32022;

const DEFAULT_FUEL: i64 = 10_000_000;
const MAX_FUEL: i64 = 200_000_000;
/// The prover may take seconds for source of this size, and longer for more.
const MAX_CODE: usize = 64 << 10;
const MAX_LINE: usize = 16 << 20;
/// Elements of an array and variables that an answer shows.
const SHOWN: usize = 2000;
/// How long the answers to the last requests may take once the client has left.
const FAREWELL: Duration = Duration::from_secs(2);

const INSTRUCTIONS: &str = "\
TrueLisp is a small typed Lisp for scripts inside other programs. A type stands before the name, the result type is inferred:
(fn:withdraw uint32:balance uint32:amount
  (requires (<= amount balance))
  (ensures (<= result balance))
  (- balance amount))
(withdraw 100 30)
Types: int8, uint12 (any size), int[0..100] (any range), bool, uint8[4] or uint8[] (arrays), str (the same as uint8[]), structs:
(struct:player str[..16]:name int[0..100]:hp) (let (player:p (type:player \"Fox\" 100)) (set (at:hp p) 50) (at:hp p))
Forms: (let (x 1 int8:y 2) ..) only y can be set, (set y 3), (if c a b), (while c ..), (for i 0 n ..), (do ..), (and ..) (or ..) (not x), + - * / % < <= > >= = !=, (at a i), (len a), (slice a from to), (set (at a i) x), \"text\", (type:uint8[] 1 2), (type:str \"n = \" n).
The compiler refuses code that might overflow, divide by zero or leave an array. Test the value first, or narrow it: (clamp:uint8 x), (check:uint8 x), (wrap:uint8 x). Loops can need (invariant ..).
Use `check` after every change, `run` to try a function, `explain` for a message, `book` for more. The book is in Russian.";

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

fn send(message: Json) {
    let mut out = std::io::stdout().lock();
    let _ = writeln!(out, "{message}").and_then(|_| out.flush());
}

/// Calls that are being worked on, by their id as text.
#[derive(Default)]
struct Calls {
    running: Mutex<HashMap<String, Arc<AtomicBool>>>,
    done: Condvar,
}

type Failure = (i64, String, Option<Json>);

fn fail<T>(code: i64, why: impl Into<String>) -> Result<T, Failure> {
    Err((code, why.into(), None))
}

pub fn serve() -> std::process::ExitCode {
    let calls = Arc::new(Calls::default());
    // An older client has introduced itself.
    let mut legacy = false;
    let mut input = std::io::stdin().lock();
    loop {
        let mut line = Vec::new();
        match std::io::Read::take(&mut input, MAX_LINE as u64).read_until(b'\n', &mut line) {
            Ok(n) if n > 0 => {}
            _ => break,
        }
        let refuse = |id: Json, (code, why, data): Failure| {
            let mut error = vec![("code".into(), code.into()), ("message".into(), why.into())];
            error.extend(data.map(|d| ("data".into(), d)));
            send(map! { "jsonrpc": "2.0", "id": id, "error": Json::Map(error) });
        };
        let text = String::from_utf8_lossy(&line);
        if text.trim().is_empty() {
            continue;
        }
        let message = match Json::parse(&text) {
            Ok(m) => m,
            Err(e) => {
                refuse(Json::Null, (BAD_JSON, e, None));
                continue;
            }
        };
        let (method, params) = (message["method"].str().map(String::from), message["params"].clone());
        let id = match message.get("id") {
            Some(id @ (Json::Int(_) | Json::Str(_))) => id.clone(),
            None if method.is_some() => {
                if method.as_deref() == Some("notifications/cancelled") {
                    if let Some(stop) = lock(&calls.running).remove(&params["requestId"].to_string()) {
                        stop.store(true, Ordering::Relaxed);
                    }
                }
                continue;
            }
            _ => {
                refuse(Json::Null, (BAD_REQUEST, "not a request: it needs a method and an id that is a string or a number".into(), None));
                continue;
            }
        };
        let Some(method) = method else {
            refuse(id, (BAD_REQUEST, "the request has no method".into(), None));
            continue;
        };
        let modern = params["_meta"].get("io.modelcontextprotocol/protocolVersion").is_some();
        let tool = method == "tools/call";
        let answer = match era(&method, &params, modern, legacy) {
            Err(e) => Err(e),
            Ok(()) if tool => known_tool(&params).map(|()| Json::Null),
            Ok(()) => answer(&method, &params, modern),
        };
        legacy |= method == "initialize" && answer.is_ok();
        match answer {
            Err(e) => refuse(id, e),
            Ok(result) if !tool => send(map! { "jsonrpc": "2.0", "id": id, "result": result }),
            Ok(_) => {
                // On a thread of its own: a hard proof must not hold up the rest.
                let (key, stop) = (id.to_string(), Arc::new(AtomicBool::new(false)));
                lock(&calls.running).insert(key.clone(), stop.clone());
                let calls = calls.clone();
                let work = move || {
                    let result = call(&params, &stop);
                    let mut running = lock(&calls.running);
                    // A cancelled call gets no answer.
                    if running.get(&key).is_some_and(|s| Arc::ptr_eq(s, &stop)) {
                        running.remove(&key);
                        send(map! { "jsonrpc": "2.0", "id": id, "result": complete(result, modern) });
                        calls.done.notify_all();
                    }
                };
                let _ = std::thread::Builder::new().stack_size(crate::lsp::STACK).spawn(work);
            }
        }
    }
    let running = lock(&calls.running);
    let _ = calls.done.wait_timeout_while(running, FAREWELL, |r| !r.is_empty());
    std::process::ExitCode::SUCCESS
}

/// Whether a request may be answered at all, by the rules of its revision.
fn era(method: &str, params: &Json, modern: bool, legacy: bool) -> Result<(), Failure> {
    let meta = &params["_meta"];
    if modern {
        let version = &meta["io.modelcontextprotocol/protocolVersion"];
        if version.str() != Some(VERSION) {
            let data = map! { "supported": vec![VERSION], "requested": version.clone() };
            return Err((OTHER_VERSION, "Unsupported protocol version".into(), Some(data)));
        }
        if !matches!(meta["io.modelcontextprotocol/clientCapabilities"], Json::Map(_)) {
            return fail(BAD_PARAMS, "_meta needs io.modelcontextprotocol/clientCapabilities");
        }
        return Ok(());
    }
    if legacy || matches!(method, "initialize" | "ping") {
        return Ok(());
    }
    fail(BAD_PARAMS, format!("_meta needs io.modelcontextprotocol/protocolVersion ({VERSION}); clients of older versions begin with initialize"))
}

/// Adds what the current revision wants in every result.
fn complete(result: Json, modern: bool) -> Json {
    let Json::Map(mut fields) = result else { return result };
    if modern {
        fields.push(("resultType".into(), "complete".into()));
        fields.push(("_meta".into(), map! { "io.modelcontextprotocol/serverInfo": server() }));
    }
    Json::Map(fields)
}

fn server() -> Json {
    map! { "name": "truemcpkit", "title": "TrueMCPkit", "version": env!("CARGO_PKG_VERSION") }
}

fn answer(method: &str, params: &Json, modern: bool) -> Result<Json, Failure> {
    // The answers change only with the program.
    let cached = |r: Json| {
        let Json::Map(mut fields) = r else { return r };
        if modern {
            fields.push(("ttlMs".into(), 3_600_000i64.into()));
            fields.push(("cacheScope".into(), "public".into()));
        }
        complete(Json::Map(fields), modern)
    };
    match method {
        "server/discover" if modern => Ok(cached(map! {
            "supportedVersions": vec![VERSION], "capabilities": map! { "tools": map! {} }, "instructions": INSTRUCTIONS,
        })),
        "tools/list" => Ok(cached(map! { "tools": tools() })),
        "initialize" if !modern => {
            let wanted = params["protocolVersion"].str().and_then(|v| LEGACY.iter().find(|&&l| l == v));
            Ok(map! {
                "protocolVersion": *wanted.unwrap_or(&LEGACY[0]), "capabilities": map! { "tools": map! {} },
                "serverInfo": server(), "instructions": INSTRUCTIONS,
            })
        }
        "ping" if !modern => Ok(map! {}),
        _ => fail(NO_METHOD, format!("Method not found: {method}")),
    }
}

fn tools() -> Vec<Json> {
    let text = |about: &str| map! { "type": "string", "description": about };
    let code = || text("The whole program: functions, externs, top-level expressions.");
    let tool = |name: &str, title: &str, about: &str, properties: Json, required: Vec<&str>| {
        map! {
            "name": name, "title": title, "description": about,
            "inputSchema": map! { "type": "object", "properties": properties, "required": required, "additionalProperties": false },
            // Nothing is changed anywhere, and nothing outside of the call is reached.
            "annotations": map! { "readOnlyHint": true, "openWorldHint": false },
        }
    };
    vec![
        tool("check", "Check a program",
            "Compile TrueLisp code and prove its contracts without running it. Returns every mistake with its line and column, \
             what it means, and a ready repair where there is one.",
            map! { "code": code() }, vec!["code"]),
        tool("run", "Run a function",
            "Compile TrueLisp code and call one function. The code has no host functions, so a program with (extern ..) does not \
             run. Returns the result, its type and the fuel used, or why the script was stopped.",
            map! {
                "code": code(),
                "function": text("Name of the function; by default main, that is all top-level expressions."),
                "arguments": map! {
                    "type": "array", "description": "Numbers, booleans, strings for str parameters, arrays for array parameters, objects for structs.",
                    "items": map! { "type": vec!["integer", "boolean", "string", "array", "object"] },
                },
                "fuel": map! {
                    "type": "integer", "minimum": 1, "maximum": MAX_FUEL, "default": DEFAULT_FUEL,
                    "description": "Upper bound on instructions; the script is stopped when it is spent.",
                },
            }, vec!["code"]),
        tool("types", "Types and exports",
            "Signatures and contracts of all functions, the host functions a program wants, and what the compiler has proved about \
             every variable. Works for programs with mistakes, too.",
            map! { "code": code() }, vec!["code"]),
        tool("explain", "Explain a message",
            "What a message of the compiler or of a stopped script means and what to do about it (in Russian).",
            map! { "message": text("The message, or a part of it.") }, vec!["message"]),
        tool("book", "Read the book",
            "Find sections of TrueLispBook, the textbook and reference (in Russian). Without a query returns the table of contents.",
            map! { "query": text("Words to look for, a form such as `slice`, or the exact title of a section.") }, vec![]),
    ]
}

fn known_tool(params: &Json) -> Result<(), Failure> {
    let Some(name) = params["name"].str() else { return fail(BAD_PARAMS, "tools/call needs the name of a tool") };
    if !matches!(params["arguments"], Json::Map(_) | Json::Null) {
        return fail(BAD_PARAMS, "the arguments of a tool must be an object");
    }
    match name {
        "check" | "run" | "types" | "explain" | "book" => Ok(()),
        _ => fail(BAD_PARAMS, format!("Unknown tool: {name}")),
    }
}

/// Runs a tool. Its own failures are results, so that the model sees them.
fn call(params: &Json, stop: &AtomicBool) -> Json {
    let args = &params["arguments"];
    let result = match params["name"].str().unwrap_or("") {
        "check" => with_code(args, stop, check_tool),
        "types" => with_code(args, stop, types_tool),
        "run" => with_code(args, stop, |s, c| run_tool(s, c, args)),
        "explain" => explain_tool(args),
        _ => book_tool(args),
    };
    let (text, data, failed) = match result {
        Ok((text, data)) => (text, data, false),
        Err(why) => (why, None, true),
    };
    let mut fields = vec![("content".to_string(), vec![map! { "type": "text", "text": text }].into())];
    fields.extend(data.map(|d| ("structuredContent".into(), d)));
    fields.push(("isError".into(), failed.into()));
    Json::Map(fields)
}

/// Text for the model, and the same as data.
type Output = Result<(String, Option<Json>), String>;

fn with_code(args: &Json, stop: &AtomicBool, f: impl FnOnce(&Source, Checked) -> Output) -> Output {
    let code = args["code"].str().ok_or("this tool needs `code`, a string")?;
    if code.len() > MAX_CODE {
        return Err(format!("the code has {} bytes, the limit is {MAX_CODE}", code.len()));
    }
    let s = Source::new(code);
    let checked = check(&s, stop).ok_or("cancelled")?;
    f(&s, checked)
}

fn meaning(message: &str) -> Option<String> {
    let (what, todo) = book::explain(message)?;
    Some(plain(what) + &todo.map_or(String::new(), |t| format!(": {}", plain(t))))
}

fn mistake(s: &Source, checked: &Checked, e: &Error) -> (String, Json) {
    let mut text = format!("{}:{}: {}", e.pos.line, e.pos.col, e.msg);
    let mut data = vec![("line".to_string(), e.pos.line.into()), ("column".into(), e.pos.col.into()), ("message".into(), e.msg.as_str().into())];
    if let Some(m) = meaning(&e.msg) {
        text += &format!("\n  {m}");
        data.push(("meaning".into(), m.into()));
    }
    let repairs = fixes(s, checked, e).into_iter().map(|f| {
        let old = &s.text[f.start..f.end];
        text += &format!("\n  repair: {} -> {}", old, f.text);
        map! { "replace": old, "with": f.text }
    });
    let repairs: Vec<Json> = repairs.collect();
    if !repairs.is_empty() {
        data.push(("repairs".into(), repairs.into()));
    }
    (text, Json::Map(data))
}

fn mistakes(s: &Source, checked: &Checked) -> (String, Vec<Json>) {
    let (texts, data): (Vec<_>, Vec<_>) = checked.mistakes.iter().map(|e| mistake(s, checked, e)).unzip();
    (texts.join("\n"), data)
}

fn check_tool(s: &Source, checked: Checked) -> Output {
    let (text, list) = mistakes(s, &checked);
    let ok = list.is_empty();
    let text = if ok { "no mistakes, all contracts are proved".into() } else { text };
    Ok((text, Some(map! { "ok": ok, "mistakes": list })))
}

/// `name: (int8, int8) -> int9`, as `tvm check` shows it.
fn result_type(s: &Source, form: usize, checked: &Checked) -> String {
    match s.function_name(form).and_then(|w| s.str(w).rsplit_once(':')) {
        Some((ty, _)) if s.head(form) == "extern" => ty.into(),
        Some((_, name)) => checked.results.get(name).filter(|t| **t != Ty::Never).map_or("unknown".into(), Ty::to_string),
        None => "unknown".into(),
    }
}

fn types_tool(s: &Source, checked: Checked) -> Output {
    let (mut text, mut functions, mut wants) = (String::new(), vec![], vec![]);
    for (form, name) in s.functions() {
        let params: Vec<&str> = s.params(form).iter().map(|&p| s.str(p)).collect();
        let result = result_type(s, form, &checked);
        let mut entry = vec![("name".to_string(), Json::from(name)), ("parameters".into(), params.clone().into()), ("result".into(), result.as_str().into())];
        let external = s.head(form) == "extern";
        text += &format!("{}({name}{}) -> {result}\n", if external { "extern " } else { "" }, params.iter().map(|p| format!(" {p}")).collect::<String>());
        for kind in ["requires", "ensures"] {
            let clauses: Vec<String> = s.contracts(form).filter(|&c| s.head(c) == kind)
                .flat_map(|c| s.nodes[c].items[1..].iter().map(|&x| s.str(x).to_string())).collect();
            clauses.iter().for_each(|c| text += &format!("  {kind} {c}\n"));
            if !clauses.is_empty() {
                entry.push((kind.into(), clauses.into()));
            }
        }
        if external { &mut wants } else { &mut functions }.push(Json::Map(entry));
    }
    // Every use of a variable, with what is known there.
    let mut values = Vec::new();
    for (i, n) in s.nodes.iter().enumerate().filter(|(_, n)| n.kind == Kind::Word) {
        let pos = s.pos(n.start);
        let is_var = matches!(s.definition(i), Some(crate::source::Def::Var(_)));
        if let Some((declared, known)) = checked.values.get(&pos).filter(|v| is_var && v.1 != Ty::Never) {
            let name = s.name(i).0;
            if values.len() < SHOWN {
                let declared = declared.map(|t| t.to_string());
                if values.is_empty() {
                    text += "variables:\n";
                }
                text += &format!("  {}:{} {name}: {known}\n", pos.line, pos.col);
                values.push(map! {
                    "line": pos.line, "column": pos.col, "name": name, "declared": declared, "known": known.to_string(),
                });
            }
        }
    }
    let (wrong, list) = mistakes(s, &checked);
    if !wrong.is_empty() {
        text += &format!("mistakes:\n{wrong}\n");
    }
    let data = map! { "functions": functions, "wants_from_host": wants, "variables": values, "mistakes": list };
    Ok((text.trim_end().into(), Some(data)))
}

fn run_tool(s: &Source, checked: Checked, args: &Json) -> Output {
    let Some(module) = checked.module.clone() else {
        return Err(format!("the code does not compile\n{}", mistakes(s, &checked).0));
    };
    let name = args["function"].str().unwrap_or(MAIN);
    let fuel = match &args["fuel"] {
        Json::Null => DEFAULT_FUEL,
        n => n.int().filter(|n| (1..=MAX_FUEL).contains(n)).ok_or(format!("fuel must be from 1 to {MAX_FUEL}"))?,
    };
    if let Some(h) = module.hosts.first() {
        return Err(format!("the program wants ({h}) from its host, but here it has none. Try functions that do without it"));
    }
    let Some(sig) = module.funcs.iter().find(|f| f.sig.name == name).map(|f| f.sig.clone()) else {
        let known: Vec<_> = s.functions().map(|(_, n)| n).collect();
        let hint = if name == MAIN { "the program has no top-level expressions; name a function" } else { "no such function" };
        return Err(format!("{hint}: {}", known.join(", ")));
    };
    let given = args["arguments"].list();
    if given.len() != sig.params.len() {
        return Err(format!("{sig} takes {} arguments, got {}", sig.params.len(), given.len()));
    }
    let number = |x: &Json| match x {
        Json::Bool(b) => Some(*b as i64),
        x => x.int(),
    };
    let mut arrays: Vec<Vec<i64>> = Vec::new();
    for (i, (x, t)) in given.iter().zip(&sig.params).enumerate() {
        let bad = || format!("argument {} must be {}, but it is {x}", i + 1, sig.type_name(*t));
        if let Type::Struct { id, count } = t {
            let st = &sig.structs[*id as usize];
            let all: Vec<&Json> = if *count == Count::One { vec![x] } else { x.list().iter().collect() };
            let packed = all.into_iter().map(|x| pack(st, x)).collect::<Result<Vec<_>, _>>();
            arrays.push(packed.map_err(|e| format!("argument {}: {e}", i + 1))?.concat());
            continue;
        }
        arrays.push(match (x, t) {
            (Json::Str(text), Type::Array { .. }) => text.bytes().map(i64::from).collect(),
            (Json::List(l), Type::Array { .. }) => l.iter().map(number).collect::<Option<_>>().ok_or_else(bad)?,
            (_, Type::Array { .. }) => return Err(bad()),
            _ => vec![number(x).ok_or_else(bad)?],
        });
    }
    let before = arrays.clone();
    let list: Vec<Arg> = arrays.iter_mut().zip(&sig.params).map(|(a, t)| match t {
        Type::Array { .. } | Type::Struct { .. } => Arg::from(a),
        _ => Arg::from(a[0]),
    }).collect();
    let limits = Limits { fuel: fuel as u64, ..Limits::default() };
    let mut vm = Instance::new(module, Host::new(), limits).map_err(|e| e.to_string())?;
    let result = vm.call_with(name, list);
    let used = vm.fuel_used();
    let value = result.map_err(|trap| {
        let trap = trap.to_string();
        let why = meaning(&trap).map_or(String::new(), |m| format!("\n  {m}"));
        format!("stopped: {trap}{why}\nfuel used: {used} of {fuel}")
    })?;
    let value = match sig.ret {
        Type::Nil => Json::Null,
        Type::Bool => (value == 1).into(),
        Type::Int { .. } => value.into(),
        Type::Array { of, .. } => array(of, &vm.result().iter().collect::<Vec<_>>()),
        Type::Struct { .. } => structs(&sig, sig.ret, &vm.result().iter().collect::<Vec<_>>()),
    };
    let ty = Ty::of(&sig, sig.ret).to_string();
    let mut text = format!("{value} : {ty}\nfuel used: {used} of {fuel}");
    let mut data = vec![("value".to_string(), value), ("type".into(), ty.into()), ("fuel_used".into(), (used as i64).into())];
    if arrays != before {
        let after = |(a, t): (&Vec<i64>, &Type)| match t {
            Type::Array { of, .. } => array(*of, a),
            Type::Struct { .. } => structs(&sig, *t, a),
            _ => a[0].into(),
        };
        let after: Json = arrays.iter().zip(&sig.params).map(after).collect::<Vec<_>>().into();
        text += &format!("\narguments after the call: {after}");
        data.push(("arguments_after".into(), after));
    }
    Ok((text, Some(Json::Map(data))))
}

/// A struct from an object or from the values of its fields in order.
fn pack(st: &Struct, x: &Json) -> Result<Vec<i64>, String> {
    let number = |x: &Json| if let Json::Bool(b) = x { Some(*b as i64) } else { x.int() };
    let item = |(i, (name, f)): (usize, &(String, Field))| {
        let x = if let Json::Map(_) = x { &x[name.as_str()] } else { &x[i] };
        let bad = || format!("{}:{name} must be {f}, but it is {x}", st.name);
        Ok(match (f, x) {
            (Field::One(Elem::Bool), Json::Bool(b)) => Item::Bool(*b),
            (Field::One(_), x) => Item::Number(x.int().ok_or_else(bad)?),
            (Field::Array(..), Json::List(l)) => Item::Array(l.iter().map(number).collect::<Option<_>>().ok_or_else(bad)?),
            (Field::Text(_), Json::Str(t)) => Item::Text(t.clone().into_bytes()),
            _ => return Err(bad()),
        })
    };
    st.pack(&st.fields.iter().enumerate().map(item).collect::<Result<Vec<_>, String>>()?)
}

fn structs(sig: &Sig, t: Type, slots: &[i64]) -> Json {
    let Type::Struct { id, count } = t else { return Json::Null };
    let st = &sig.structs[id as usize];
    let one = |slots: &[i64]| {
        let items = st.fields.iter().zip(st.unpack(slots)).map(|((name, f), item)| {
            (name.clone(), match item {
                Item::Number(n) => n.into(),
                Item::Bool(b) => b.into(),
                Item::Text(t) => String::from_utf8_lossy(&t).into_owned().into(),
                Item::Array(a) => array(if let Field::Array(of, _) = f { *of } else { Elem::Bool }, &a),
            })
        });
        Json::Map(items.collect())
    };
    let mut all: Vec<Json> = slots.chunks(st.slots()).take(SHOWN).map(one).collect();
    if count == Count::One { all.pop().unwrap_or(Json::Null) } else { all.into() }
}

/// Bytes that are text become a string. Long arrays are cut.
fn array(of: Elem, values: &[i64]) -> Json {
    if of == (Elem::Int { lo: 0, hi: 255 }) {
        let bytes = values.iter().map(|&v| v as u8).collect();
        let printable = |t: &String| !t.contains(|c: char| c.is_control() && c != '\n' && c != '\t');
        if let Some(t) = String::from_utf8(bytes).ok().filter(printable) {
            return t.into();
        }
    }
    let one = |&v: &i64| if of == Elem::Bool { Json::Bool(v == 1) } else { Json::Int(v) };
    let mut out: Vec<Json> = values.iter().take(SHOWN).map(one).collect();
    if values.len() > SHOWN {
        out.push(format!("and {} more", values.len() - SHOWN).into());
    }
    out.into()
}

fn explain_tool(args: &Json) -> Output {
    let message = args["message"].str().ok_or("this tool needs `message`, a string")?;
    match meaning(message) {
        Some(m) => Ok((m.clone(), Some(map! { "meaning": m }))),
        None => Err("this message is not in the book; `book` with its words may help".into()),
    }
}

fn book_tool(args: &Json) -> Output {
    let query = args["query"].str().unwrap_or("").trim();
    if query.is_empty() {
        let mut text = String::new();
        let mut last = "";
        for s in book::sections() {
            // The first heading of a chapter is its title.
            text += &if s.chapter == last { format!("  {}\n", s.title) } else { format!("{}\n", s.title) };
            last = s.chapter;
        }
        return Ok((text, None));
    }
    let found = book::search(query);
    if found.is_empty() {
        return Err(format!("nothing in the book about {query:?}; without a query this tool returns the table of contents"));
    }
    let best: Vec<String> = found.iter().take(3).map(|s| format!("# {} ({})\n\n{}", s.title, s.chapter, s.text)).collect();
    let more: Vec<_> = found.iter().skip(3).take(10).map(|s| s.title).collect();
    let more = if more.is_empty() { String::new() } else { format!("\n\nMore: {}", more.join("; ")) };
    Ok((best.join("\n\n") + &more, None))
}
