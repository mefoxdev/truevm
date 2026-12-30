//! Keeps TrueLispBook honest: every example in it is compiled, run or compared
//! with a real file. Comments inside the examples say what to expect:
//!
//!   ; => 4094 : int13 [-4096..4094]     value and type of the program
//!   ; печатает: 0 1 4                   what `print` received
//!   ; показывает: раз | два             what `show` received
//!   ; ошибка: needs a size              part of the compiler's message
//!   ; остановка: out of range           part of the trap's message
//!   ; тип add: (int8) -> int8           inferred type of a function
//!   ; stock возвращает 500              what a host function answers
//!   ; хост: (f 1 2) => 3                a call from the host, or
//!   ; хост: (f 1 2) => остановка: text
//!   ; хост: (f [1 2 3] 4) => [5 6 7]  what an array holds after the call; it
//!                                     never changes if the script was stopped
//!   ; хост: (f "text" 1) => "text"    text as an argument and as the result
//!
//! Code in other languages must follow `<!-- file: path -->` and be a verbatim
//! part of that file. `console` blocks are executed.

use std::{cell::RefCell, collections::HashMap, fs, path::Path, process::Command, rc::Rc};
use truelisp::Ty;
use truevm::{Arg, Host, Instance, Limits, Module, Sig, Type, Value};

const ROOT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");

struct Block {
    at: String,
    lang: String,
    file: Option<String>,
    text: String,
}

fn pages() -> Vec<(String, String)> {
    let mut out: Vec<_> = fs::read_dir(format!("{ROOT}/book/src"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "md"))
        .map(|p| (p.file_name().unwrap().to_str().unwrap().into(), fs::read_to_string(p).unwrap()))
        .collect();
    out.sort();
    out
}

fn blocks() -> Vec<Block> {
    let mut out = Vec::new();
    for (name, text) in pages() {
        let mut open: Option<Block> = None;
        let mut file = None;
        for (i, line) in text.lines().enumerate() {
            match (&mut open, line.strip_prefix("```")) {
                (None, Some(lang)) => {
                    let at = format!("{name}:{}", i + 1);
                    open = Some(Block { at, lang: lang.into(), file: file.take(), text: String::new() });
                }
                (Some(_), Some(_)) => out.extend(open.take()),
                (Some(b), None) => b.text += &format!("{line}\n"),
                (None, None) => {
                    let marker = line.strip_prefix("<!-- file: ").and_then(|l| l.strip_suffix(" -->"));
                    file = marker.map(String::from);
                }
            }
        }
        assert!(open.is_none(), "{name}: unclosed code block");
    }
    out
}

fn low(t: Type) -> i64 {
    if let Type::Int { lo, .. } = t { lo } else { 0 }
}

fn check_lisp(b: &Block) {
    let at = &b.at;
    let notes: Vec<&str> = b.text.lines().filter_map(|l| l.trim().strip_prefix("; ")).collect();
    let note = |p: &str| notes.iter().filter_map(|n| n.strip_prefix(p)).collect::<Vec<_>>();
    let compiled = truelisp::compile(&b.text);
    if let [want] = note("ошибка: ")[..] {
        let e = compiled.err().unwrap_or_else(|| panic!("{at}: compiled, expected: {want}"));
        assert!(e.to_string().contains(want), "{at}: {e}");
        return;
    }
    let m = compiled.unwrap_or_else(|e| panic!("{at}: {e}"));

    for t in note("тип ") {
        let (name, want) = t.split_once(": ").unwrap();
        let f = m.funcs.iter().find(|f| f.sig.name == name);
        assert_eq!(show(&f.unwrap_or_else(|| panic!("{at}: no {name}")).sig), want, "{at}");
    }

    let answers: HashMap<&str, i64> = notes
        .iter()
        .filter_map(|n| n.split_once(" возвращает "))
        .map(|(name, v)| (name, v.parse().unwrap()))
        .collect();
    let printed = Rc::new(RefCell::new(Vec::new()));
    let shown = Rc::new(RefCell::new(Vec::new()));
    let mut host = Host::new();
    for sig in &m.hosts {
        let answer = answers.get(sig.name.as_str()).copied().unwrap_or(low(sig.ret));
        if sig.name == "show" {
            let log = shown.clone();
            host.add_with(&sig.to_string(), move |a| {
                let [Value::Array(text)] = a else { panic!("show takes one text") };
                log.borrow_mut().push(text.text());
                Ok(answer)
            })
            .unwrap();
            continue;
        }
        let (log, is_print) = (printed.clone(), sig.name == "print");
        host.add(&sig.to_string(), move |a| {
            if is_print {
                log.borrow_mut().push(a[0].to_string());
            }
            Ok(answer)
        })
        .unwrap();
    }
    let main = m.funcs.iter().find(|f| f.sig.name == "main").map(|f| f.sig.clone());
    let mut vm = Instance::new(m, host, Limits::default()).unwrap();
    let ran = main.map(|sig| (vm.call("main", &[]), sig));
    if let [want] = note("=> ")[..] {
        let (v, sig) = ran.clone().unwrap_or_else(|| panic!("{at}: nothing to run"));
        let v = v.unwrap();
        let v = match sig.ret {
            Type::Array { .. } => array(&vm),
            Type::Struct { id, .. } => {
                let st = &sig.structs[id as usize];
                let slots: Vec<i64> = vm.result().iter().collect();
                slots.chunks(st.slots()).map(|s| st.show(s)).collect::<Vec<_>>().join(" ")
            }
            _ => v.to_string(),
        };
        assert_eq!(format!("{v} : {}", Ty::of(&sig, sig.ret)), want, "{at}");
    } else if let [want] = note("остановка: ")[..] {
        let trap = ran.clone().unwrap().0.unwrap_err().to_string();
        assert!(trap.contains(want), "{at}: {trap}");
    } else if let Some((Err(trap), _)) = &ran {
        panic!("{at}: {trap}");
    }
    if let [want] = note("печатает: ")[..] {
        assert_eq!(printed.borrow().join(" "), want, "{at}");
    }
    for call in note("хост: ") {
        let (call, want) = call.split_once(" => ").unwrap();
        let numbers = |s: &str| -> Vec<i64> { s.split_whitespace().map(|w| w.parse().unwrap()).collect() };
        let (name, mut rest) = call.trim_matches(['(', ')']).split_once(' ').unwrap();
        // Arrays and runs of plain numbers, in order.
        let mut parts: Vec<(bool, Vec<i64>)> = Vec::new();
        while let Some(i) = rest.find(['[', '"']) {
            let (before, tail) = (&rest[..i], &rest[i + 1..]);
            let text = rest[i..].starts_with('"');
            let (inside, after) = tail.split_once(if text { '"' } else { ']' }).unwrap();
            let inside = if text { inside.bytes().map(i64::from).collect() } else { numbers(inside) };
            parts.extend([(false, numbers(before)), (true, inside)]);
            rest = after;
        }
        parts.push((false, numbers(rest)));
        let before = parts.clone();
        let args: Vec<Arg> = parts
            .iter_mut()
            .flat_map(|(array, xs)| match array {
                true => vec![Arg::from(xs)],
                false => xs.iter().map(|&x| Arg::from(x)).collect(),
            })
            .collect();
        let got = vm.call_with(name, args);
        assert!(got.is_ok() || parts == before, "{at}: {call} was stopped, but changed an array");
        match (got, want.strip_prefix("остановка: ")) {
            (Ok(_), None) if want.starts_with('[') => {
                let arrays = parts.iter().filter(|(array, _)| *array);
                let shown: Vec<_> = arrays.map(|(_, xs)| format!("{xs:?}").replace(',', "")).collect();
                assert_eq!(shown.join(" "), want, "{at}")
            }
            (Ok(_), None) if want.starts_with('"') => assert_eq!(array(&vm), want, "{at}"),
            (Ok(v), None) => assert_eq!(v.to_string(), want, "{at}"),
            (Err(t), Some(want)) => assert!(t.to_string().contains(want), "{at}: {t}"),
            (got, _) => panic!("{at}: {call} gave {got:?}, not {want}"),
        }
    }
    if let [want] = note("показывает: ")[..] {
        assert_eq!(shown.borrow().join(" | "), want, "{at}");
    }
    // A comment that looks like an expectation must be one.
    let known = ["=> ", "печатает: ", "показывает: ", "остановка: ", "тип ", "хост: "];
    for n in notes.iter().filter(|n| n.contains("=>") || n.contains(": ")) {
        assert!(b.file.is_some() || known.iter().any(|k| n.starts_with(k)), "{at}: unknown note {n:?}");
    }
}

/// The array that the last call returned: bytes as text, the rest as numbers.
fn array(vm: &Instance) -> String {
    let a = vm.result();
    match a.range() {
        (0, 255) => format!("{:?}", a.text()),
        _ => format!("{:?}", a.iter().collect::<Vec<_>>()),
    }
}

fn show(s: &Sig) -> String {
    let params: Vec<_> = s.params.iter().map(|&t| Ty::of(s, t).to_string()).collect();
    format!("({}) -> {}", params.join(", "), Ty::of(s, s.ret))
}

#[test]
fn programs_do_what_the_book_says() {
    let all = blocks();
    let programs: Vec<_> = all.iter().filter(|b| b.lang == "lisp" && b.file.is_none()).collect();
    assert!(programs.len() > 40, "only {} examples were found", programs.len());
    // Check them all before failing, so one run lists every mistake.
    let wrong = programs.iter().filter(|b| std::panic::catch_unwind(|| check_lisp(b)).is_err());
    assert_eq!(wrong.count(), 0, "examples are wrong, see above");
}

#[test]
fn excerpts_match_their_files() {
    for b in blocks() {
        match (&b.file, b.lang.as_str()) {
            (Some(f), _) => {
                let file = fs::read_to_string(format!("{ROOT}/{f}")).unwrap_or_else(|e| panic!("{}: {f}: {e}", b.at));
                assert!(file.contains(&b.text), "{}: not in {f}:\n{}", b.at, b.text);
            }
            (None, "lisp" | "console" | "sh" | "text") => {}
            (None, lang) => panic!("{}: a {lang:?} block needs <!-- file: .. -->", b.at),
        }
    }
}

#[test]
fn console_sessions_are_real() {
    let bin = Path::new(env!("CARGO_BIN_EXE_tvm")).parent().unwrap().display();
    let path = format!("{bin}:{}", std::env::var("PATH").unwrap());
    let mut n = 0;
    for b in blocks().iter().filter(|b| b.lang == "console") {
        for step in b.text.split("$ ").skip(1) {
            let (command, want) = step.split_once('\n').unwrap();
            let out = Command::new("sh")
                .args(["-c", &format!("{command} 2>&1")])
                .env("PATH", &path)
                .current_dir(ROOT)
                .output()
                .unwrap();
            assert_eq!(String::from_utf8_lossy(&out.stdout), want, "{}: {command}", b.at);
            n += 1;
        }
    }
    assert!(n > 8, "only {n} commands were found");
}

#[test]
fn links_lead_somewhere() {
    let pages = pages();
    let summary = &pages.iter().find(|(n, _)| n == "SUMMARY.md").unwrap().1;
    for (name, text) in &pages {
        assert!(name == "SUMMARY.md" || summary.contains(&format!("({name})")), "{name} is not in SUMMARY.md");
        for link in text.split("](").skip(1).map(|l| l.split(')').next().unwrap()) {
            let (file, anchor) = link.split_once('#').unwrap_or((link, ""));
            assert!(Path::new(&format!("{ROOT}/book/src/{file}")).exists(), "{name}: {link}");
            let slug = |h: &str| h.trim_start_matches('#').trim().to_lowercase().replace(' ', "-");
            let page = &pages.iter().find(|(n, _)| n == file);
            let found = page.is_some_and(|(_, t)| t.lines().any(|l| l.starts_with('#') && slug(l) == anchor));
            assert!(anchor.is_empty() || found, "{name}: {link}");
        }
    }
}

/// The messages explained in errors.md must still exist.
#[test]
fn error_messages_are_current() {
    let source: String = ["truevm/src/interp.rs", "truevm/src/verify.rs", "truevm/src/bytecode.rs", "truelisp/src/reader.rs", "truelisp/src/compile.rs"]
        .map(|f| fs::read_to_string(format!("{ROOT}/crates/{f}")).unwrap())
        .concat()
        .replace("\\\n", "\n");
    let source = source.split_whitespace().collect::<Vec<_>>().join(" ");
    let text = &pages().into_iter().find(|(n, _)| n == "errors.md").unwrap().1;
    for row in text.lines().filter_map(|l| l.strip_prefix("| `")) {
        for message in row.split(" |").next().unwrap().split('`').step_by(2) {
            // "ensures: cannot prove" is put together from two parts.
            for part in message.split(": ") {
                assert!(source.contains(part.trim()), "{message:?} is no longer a message");
            }
        }
    }
}

/// Modules survive a round trip, so the book's `build` and `run` agree.
#[test]
fn examples_run_from_bytecode() {
    for f in ["add", "mod", "contracts", "arrays", "text", "structs"] {
        let src = fs::read_to_string(format!("{ROOT}/examples/{f}.tl")).unwrap();
        let m = truelisp::compile(&src).unwrap();
        assert_eq!(Module::decode(&m.encode()).unwrap(), m);
    }
}
