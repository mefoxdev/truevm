//! Talks to `tvm lsp` the way an editor does.

#[path = "../src/json.rs"]
mod json;

use json::Json;
use std::io::{BufRead, BufReader, Read, Write};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{channel, Receiver};
use std::time::{Duration, Instant};

struct Editor {
    server: Child,
    input: Option<ChildStdin>,
    output: Receiver<Json>,
    /// Notifications that came while waiting for an answer.
    notes: Vec<Json>,
    next: i64,
    version: i64,
}

const URI: &str = "file:///мод.tl";
const LONG: Duration = Duration::from_secs(60);

impl Editor {
    fn raw() -> Editor {
        let mut server = Command::new(env!("CARGO_BIN_EXE_tvm"))
            .args(["lsp", "--stdio"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut out = BufReader::new(server.stdout.take().unwrap());
        let (tell, output) = channel();
        std::thread::spawn(move || loop {
            let mut header = String::new();
            if out.read_line(&mut header).unwrap() == 0 {
                return;
            }
            let n: usize = header.trim().strip_prefix("Content-Length: ").unwrap().parse().unwrap();
            out.read_line(&mut header).unwrap();
            let mut body = vec![0; n];
            out.read_exact(&mut body).unwrap();
            if tell.send(Json::parse(std::str::from_utf8(&body).unwrap()).unwrap()).is_err() {
                return;
            }
        });
        let input = server.stdin.take();
        Editor { server, input, output, notes: vec![], next: 0, version: 0 }
    }
    fn new(capabilities: Json) -> Editor {
        let mut e = Editor::raw();
        let hello = e.ask("initialize", map! { "processId": Json::Null, "rootUri": Json::Null, "capabilities": capabilities });
        let c = &hello["capabilities"];
        for ability in ["hoverProvider", "definitionProvider", "documentSymbolProvider"] {
            assert_eq!(c[ability], Json::Bool(true));
        }
        e.tell("initialized", map! {});
        e
    }
    fn open(text: &str) -> Editor {
        let mut e = Editor::new(map! {});
        let doc = map! { "uri": URI, "languageId": "truelisp", "version": 0, "text": text };
        e.tell("textDocument/didOpen", map! { "textDocument": doc });
        e
    }
    fn change(&mut self, text: &str) {
        self.version += 1;
        let doc = map! { "uri": URI, "version": self.version };
        self.tell("textDocument/didChange", map! { "textDocument": doc, "contentChanges": vec![map! { "text": text }] });
    }
    fn send(&mut self, body: &str) {
        let input = self.input.as_mut().unwrap();
        write!(input, "Content-Length: {}\r\nContent-Type: x\r\n\r\n{body}", body.len()).unwrap();
        input.flush().unwrap();
    }
    fn tell(&mut self, method: &str, params: Json) {
        self.send(&map! { "jsonrpc": "2.0", "method": method, "params": params }.to_string());
    }
    fn wait(&mut self) -> Json {
        self.output.recv_timeout(LONG).expect("the server is silent")
    }
    fn ask_for_all(&mut self, method: &str, params: Json) -> Json {
        self.next += 1;
        self.send(&map! { "jsonrpc": "2.0", "id": self.next, "method": method, "params": params }.to_string());
        loop {
            let m = self.wait();
            if m["id"] == Json::Int(self.next) {
                return m;
            }
            self.notes.push(m);
        }
    }
    fn ask(&mut self, method: &str, params: Json) -> Json {
        let m = self.ask_for_all(method, params);
        m.get("result").unwrap_or_else(|| panic!("{method}: {m}")).clone()
    }
    /// Asks about a place in the document.
    fn at(&mut self, method: &str, (line, character): (usize, usize)) -> Json {
        let params = map! {
            "textDocument": map! { "uri": URI }, "position": map! { "line": line, "character": character },
        };
        self.ask(&format!("textDocument/{method}"), params)
    }
    /// Diagnostics of the current version.
    fn mistakes(&mut self) -> Vec<Json> {
        loop {
            let m = if self.notes.is_empty() { self.wait() } else { self.notes.remove(0) };
            assert_eq!(m["method"].str(), Some("textDocument/publishDiagnostics"));
            if m["params"]["version"] == Json::Int(self.version) {
                return m["params"]["diagnostics"].list().to_vec();
            }
        }
    }
    fn stop(mut self) {
        assert!(self.ask("shutdown", Json::Null).is_null());
        assert_eq!(self.ask_for_all("textDocument/hover", map! {})["error"]["code"], Json::Int(-32600));
        self.send(r#"{"jsonrpc":"2.0","method":"exit"}"#);
        assert!(self.server.wait().unwrap().success());
    }
}

/// Line and UTF-16 column of the `nth` place where `what` stands, plus `skip`.
fn place(text: &str, what: &str, nth: usize, skip: usize) -> (usize, usize) {
    let at = text.match_indices(what).nth(nth).unwrap_or_else(|| panic!("no {what}")).0 + skip;
    let line = text[..at].matches('\n').count();
    (line, text[..at].rsplit('\n').next().unwrap().encode_utf16().count())
}
fn point(p: &Json) -> (usize, usize) {
    (p["line"].int().unwrap() as usize, p["character"].int().unwrap() as usize)
}
fn covers(text: &str, range: &Json, what: &str) {
    let start = point(&range["start"]);
    let end = point(&range["end"]);
    let line: Vec<u16> = text.lines().nth(start.0).unwrap().encode_utf16().collect();
    assert_eq!(start.0, end.0, "{range}");
    assert_eq!(String::from_utf16(&line[start.1..end.1]).unwrap(), what);
}

const SCRIPT: &str = "\
(extern nil:show str:text)

; Сколько осталось после удара.
; Меньше нуля не бывает.
(fn:hit uint16:hp uint16:dose
  (requires (> hp 0))
  (if (< dose hp) (- hp dose) 0))

(fn:tell str:имя uint16:hp
  (let (left (hit (check:int[1..65535] hp) 5)
        uint8:n 3)
    (set n 7)
    (show (type:str \"😀 \" имя \": \" left n))))
";

#[test]
fn an_editor_gets_answers() {
    let mut e = Editor::open(SCRIPT);
    assert_eq!(e.mistakes(), []);
    let s = SCRIPT;
    let mut hover = |what, nth, skip| e.at("hover", place(s, what, nth, skip))["contents"]["value"].str().unwrap_or("").to_string();
    // A variable: its declaration and what is proved about it here.
    assert_eq!(hover("hp dose", 0, 0), "```lisp\nuint16:hp\n```\nздесь от 1 до 65535");
    assert_eq!(hover("uint16:hp", 0, 8), "```lisp\nuint16:hp\n```");
    assert_eq!(hover("left n", 0, 1), "```lisp\nleft : uint16\n```\nпостоянное значение");
    assert_eq!(hover("left n", 0, 5), "```lisp\nuint8:n\n```\nздесь равно 7");
    // A function: signature, contracts, the comment above it.
    let hit = hover("(hit (", 0, 2);
    assert!(hit.contains("(hit uint16:hp uint16:dose) -> uint16\n  (requires (> hp 0))"), "{hit}");
    assert!(hit.contains("Меньше нуля не бывает.") && hit.contains("значение: `uint16`"), "{hit}");
    assert!(hover("(show", 0, 1).contains("(show str:text) -> nil"));
    // Built-in forms are explained by the book, expressions have a type.
    let minus = hover("(- hp", 0, 1);
    assert!(minus.contains("`+ - *`") && minus.contains("значение: `uint16"), "{minus}");
    assert!(hover("(- hp", 0, 0).contains("значение: `uint16"));
    assert!(hover("check:", 0, 2).contains("программа останавливается"));
    assert!(hover("\"😀", 0, 1).contains("uint8[5]"));
    assert_eq!(hover("; Меньше", 0, 4), "");

    // Definitions; the columns after the smiley are in UTF-16.
    let mut goes = |what, nth, skip, to| {
        let d = e.at("definition", place(s, what, nth, skip));
        assert_eq!(d["uri"].str(), Some(URI));
        covers(s, &d["range"], to);
        point(&d["range"]["start"])
    };
    assert_eq!(goes("имя \": \"", 0, 0, "имя"), place(s, "имя uint16", 0, 0));
    assert_eq!(goes("left n)", 0, 0, "left"), place(s, "left (hit", 0, 0));
    assert_eq!(goes("(hit (", 0, 1, "hit"), place(s, "hit uint16", 0, 0));
    assert_eq!(goes("(show (", 0, 1, "show"), place(s, "show str", 0, 0));
    assert!(e.at("definition", place(s, "type:str", 0, 0)).is_null());

    let list = e.at("documentSymbol", (0, 0));
    let names: Vec<_> = list.list().iter().map(|x| x["name"].str().unwrap()).collect();
    assert_eq!(names, ["show", "hit", "tell"]);
    assert_eq!(point(&list[1]["location"]["range"]["start"]), (4, 0));

    let help = e.at("signatureHelp", place(s, " 5)", 0, 1));
    assert_eq!(help["signatures"][0]["label"].str(), Some("(hit uint16:hp uint16:dose) -> uint16"));
    assert_eq!((&help["activeParameter"], &help["signatures"][0]["parameters"][1]["label"]), (&Json::Int(1), &Json::from("uint16:dose")));
    let help = e.at("signatureHelp", place(s, "(if (", 0, 4));
    assert_eq!(help["signatures"][0]["label"].str(), Some("(if условие то иначе)"));
    assert!(e.at("signatureHelp", place(s, "dose hp) (-", 0, 5)).is_null());
    e.stop();
}

#[test]
fn structs_are_known_to_the_editor() {
    let s = "; Игрок.\n(struct:player str[..8]:name int[0..100]:hp)\n(fn:f player:p (type:str (at:name p) (at:hp p)))\n(fn:g (f (type:player \"a\" 5)))";
    let mut e = Editor::open(s);
    assert_eq!(e.mistakes(), []);
    let mut hover = |what, skip| e.at("hover", place(s, what, 0, skip))["contents"]["value"].str().unwrap_or("").to_string();
    let field = hover("at:hp", 4);
    assert!(field.contains("int[0..100]:hp") && field.contains("поле player") && field.contains("значение: `int8 [0..100]`"), "{field}");
    assert!(hover("type:player", 6).contains("(struct:player str[..8]:name int[0..100]:hp)\n```\nИгрок."));
    assert!(hover("player:p", 7).contains("player:p"));
    let mut goes = |what, skip| point(&e.at("definition", place(s, what, 0, skip))["range"]["start"]);
    assert_eq!(goes("at:hp", 4), place(s, "hp)", 0, 0));
    assert_eq!(goes("type:player", 6), place(s, "player str", 0, 0));
    let names: Vec<_> = e.at("documentSymbol", (0, 0)).list().iter().map(|x| (x["name"].to_string(), x["kind"].int().unwrap())).collect();
    assert_eq!(names, [("\"player\"".to_string(), 23), ("\"f\"".into(), 12), ("\"g\"".into(), 12)]);
    let now = format!("{s}\n(at:");
    e.change(&now);
    let list = e.at("completion", (4, 4));
    let labels: Vec<_> = list.list().iter().map(|c| (c["label"].str().unwrap(), c["detail"].str().unwrap())).collect();
    assert_eq!(labels, [("name", "str[..8]"), ("hp", "int[0..100]")]);
    e.change(&format!("{s}\n(type:"));
    assert_eq!(e.at("completion", (4, 6))[0]["label"].str(), Some("player"));
    e.stop();
}

#[test]
fn mistakes_have_a_place_a_reason_and_a_repair() {
    // Text, what is underlined, a part of the message, and what the first repair gives.
    let cases = [
        ("(fn:f int8:я int8:b (/ я b))", "b", "делитель", Some("(fn:f int8:я int8:b (if (= b 0) 0 (/ я b)))")),
        ("(fn:f int8:a (% 9 (+ a 1)))", "(+ a 1)", "divisor", Some("(fn:f int8:a (let (d (+ a 1)) (if (= d 0) 0 (% 9 d))))")),
        ("(fn:g uint8:x x) (fn:f uint8:x (g (+ x 1)))", "(+ x 1)", "clamp", Some("(fn:g uint8:x x) (fn:f uint8:x (g (clamp:uint8 (+ x 1))))")),
        ("(fn:f str:s uint8:i (at s i))", "i", "индекс", Some("(fn:f str:s uint8:i (if (< i (len s)) (at s i) 0))")),
        ("(fn:f bool[]:s int8:i (at s (- i 1)))", "(- i 1)", "inside", Some("(fn:f bool[]:s int8:i (if (and (>= (- i 1) 0) (< (- i 1) (len s))) (at s (- i 1)) false))")),
        ("(fn:f str:s int8:i (set (at s i) 1))", "i", "inside", Some("(fn:f str:s int8:i (if (and (>= i 0) (< i (len s))) (set (at s i) 1)))")),
        ("(fn:f int64:a (+ a 1))", "(+ a 1)", "int64", Some("(fn:f int64:a (wrap:int64 (+ a 1)))")),
        ("(fn:f int8:a (requires (> (/ 5 a) 0)) 1)", "a", "divisor", None),
        ("(fn:f int8:x (+ x \"я\" y))", "\"я\"", "array", None),
        ("(fn:f int8:x y)", "y", "unknown name y", None),
    ];
    let mut e = Editor::open("");
    assert_eq!(e.mistakes(), []);
    for (text, under, why, repaired) in cases {
        e.change(text);
        let found = e.mistakes();
        assert_eq!(found.len(), 1, "{text}: {found:?}");
        covers(text, &found[0]["range"], under);
        assert!(found[0]["message"].str().unwrap().contains(why), "{}", found[0]);
        let context = map! { "diagnostics": found.clone() };
        let params = map! { "textDocument": map! { "uri": URI }, "range": found[0]["range"].clone(), "context": context };
        let actions = e.ask("textDocument/codeAction", params);
        let Some(want) = repaired else {
            assert_eq!(actions.list(), [], "{text}");
            continue;
        };
        let edit = &actions[0]["edit"]["changes"][URI][0];
        let byte = |p| (0..=text.len()).find(|&i| text.is_char_boundary(i) && text[..i].encode_utf16().count() == p).unwrap();
        let (from, to) = (byte(point(&edit["range"]["start"]).1), byte(point(&edit["range"]["end"]).1));
        let after = format!("{}{}{}", &text[..from], edit["newText"].str().unwrap(), &text[to..]);
        assert_eq!(after, want);
        e.change(&after);
        assert_eq!(e.mistakes(), [], "{after}");
    }
    e.stop();
}

#[test]
fn unfinished_code_is_still_understood() {
    let text = "\
(fn:one uint8:a (+ a 1))
(fn:two uint8:b (let (x (one b)) (+ x (on
(fn:three uint8:c (/ 1 c))
(fn:four uint8:d (+ (two d) d \"
(fn:five uint8:e (one e))
";
    let mut e = Editor::open(text);
    // One mistake for each damaged function, and those of the others.
    let found: Vec<_> = e.mistakes().iter().map(|m| (m["range"]["start"]["line"].int().unwrap(), m["message"].str().unwrap().to_string())).collect();
    assert_eq!(found.iter().map(|f| f.0).collect::<Vec<_>>(), [1, 2, 3], "{found:?}");
    assert!(found[0].1.contains("never closed") && found[1].1.contains("divisor") && found[2].1.contains("never closed"));
    assert!(e.at("hover", place(text, "(one e", 0, 1))["contents"]["value"].str().unwrap().contains("-> int10"));
    assert_eq!(point(&e.at("definition", place(text, "(+ x", 0, 3))["range"]["start"]), place(text, "x (one", 0, 0));
    assert_eq!(e.at("documentSymbol", (0, 0)).list().len(), 5);
    let labels = |list: Json| list.list().iter().map(|c| c["label"].str().unwrap().to_string()).collect::<Vec<_>>();
    let list = labels(e.at("completion", place(text, "(on\n", 0, 3)));
    assert!(["one", "two", "five", "if", "type:"].iter().all(|w| list.contains(&w.to_string())), "{list:?}");
    // Names in scope come first, the nearest before the others.
    let text = "(fn:f uint8:abc (let (имя 5 uint8:n 2) (+ и";
    e.change(text);
    let list = e.at("completion", (0, text.encode_utf16().count()));
    assert_eq!(labels(list.clone())[..3], ["n", "имя", "abc"]);
    assert_eq!(list[0]["detail"].str(), Some("uint8"));
    covers(text, &list[0]["textEdit"]["range"], "и");
    e.change("(check:u");
    let list = e.at("completion", (0, 8));
    assert!(labels(list.clone()).contains(&"uint8".into()));
    covers("(check:u", &list[0]["textEdit"]["range"], "u");
    for quiet in ["; коммент", "(f \"стро", "(fn:nam"] {
        e.change(quiet);
        assert_eq!(e.at("completion", (0, quiet.encode_utf16().count())).list(), [], "{quiet}");
    }
    e.stop();
}

/// Typing must never bring the server down: every beginning of a file, with a
/// question about its end.
#[test]
fn typing_letter_by_letter() {
    let text = include_str!("../../../examples/text.tl");
    let mut e = Editor::open("");
    for (n, (cut, _)) in text.char_indices().enumerate().filter(|(n, _)| n % 5 == 0) {
        let now = &text[..cut];
        e.change(now);
        let end = place(&format!("{now}~"), "~", 0, 0);
        for method in ["hover", "definition", "completion", "signatureHelp", "documentSymbol"] {
            if n % 25 == 0 || method == "completion" {
                e.at(method, end);
            }
        }
    }
    e.change(text);
    assert_eq!(e.mistakes(), []);
    e.stop();
}

#[test]
fn a_hard_proof_does_not_hold_up_answers() {
    // Takes the prover many seconds, see garbage.rs in the compiler.
    let hard = format!("(fn:easy uint8:x x)\n(fn:f str:s {})", "(if (> (len s) 3) (at s 1) 0) ".repeat(1800));
    let mut e = Editor::open(&hard);
    for i in 0..5 {
        let start = Instant::now();
        assert!(e.at("hover", (0, 5))["contents"]["value"].str().unwrap().contains("easy"));
        assert!(!e.at("completion", (0, 1)).list().is_empty());
        assert!(start.elapsed() < Duration::from_millis(1500), "{:?}", start.elapsed());
        e.change(&format!("{hard}{i}"));
    }
    // The finished text gets its answer without waiting for the abandoned ones.
    let start = Instant::now();
    e.change("(fn:easy uint8:x (/ 1 x))");
    assert_eq!(e.mistakes().len(), 1);
    assert!(start.elapsed() < Duration::from_secs(3), "{:?}", start.elapsed());
    e.stop();
}

#[test]
fn the_protocol_is_kept() {
    let mut e = Editor::raw();
    assert_eq!(e.ask_for_all("textDocument/hover", map! {})["error"]["code"], Json::Int(-32002));
    e.send("{broken");
    assert_eq!(e.wait()["error"]["code"], Json::Int(-32700));
    let general = map! { "general": map! { "positionEncodings": vec!["utf-32", "utf-8"] },
        "textDocument": map! { "documentSymbol": map! { "hierarchicalDocumentSymbolSupport": true } } };
    let hello = e.ask("initialize", map! { "capabilities": general });
    assert_eq!(hello["capabilities"]["positionEncoding"].str(), Some("utf-8"));
    e.tell("initialized", map! {});
    e.tell("$/setTrace", map! { "value": "off" });
    assert_eq!(e.ask_for_all("textDocument/rename", map! {})["error"]["code"], Json::Int(-32601));
    assert!(e.at("hover", (5, 5)).is_null()); // a file that is not open

    // Columns in bytes now: the Russian letter takes two.
    let doc = map! { "uri": URI, "languageId": "truelisp", "version": 0, "text": "(fn:я uint8:x y)\r\n(я 1)\r\n" };
    e.tell("textDocument/didOpen", map! { "textDocument": doc });
    let found = e.mistakes();
    assert_eq!(point(&found[0]["range"]["start"]), (0, 15));
    assert_eq!(point(&e.at("definition", (1, 2))["range"]["end"]), (0, 6));
    let symbols = e.at("documentSymbol", (0, 0));
    assert_eq!(point(&symbols[0]["selectionRange"]["start"]), (0, 4));
    // Closing a file clears what was said about it.
    e.tell("textDocument/didClose", map! { "textDocument": map! { "uri": URI } });
    let gone = e.wait();
    assert_eq!((gone["params"]["uri"].str(), gone["params"]["diagnostics"].list()), (Some(URI), &[][..]));
    e.stop();

    // An editor that disappears does not leave the server behind.
    let mut e = Editor::open("(+ 1 2)");
    e.input = None;
    assert_eq!(e.server.wait().unwrap().code(), Some(1));
}
