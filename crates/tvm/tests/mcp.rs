//! Talks to `tvm mcp` the way an agent's program does.

#[path = "../src/json.rs"]
mod json;

use json::Json;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{channel, Receiver};
use std::time::{Duration, Instant};

struct Client {
    server: Child,
    input: Option<ChildStdin>,
    output: Receiver<Json>,
    next: i64,
    /// Sent with every request.
    meta: Option<Json>,
}

fn modern(version: &str) -> Json {
    map! {
        "io.modelcontextprotocol/protocolVersion": version,
        "io.modelcontextprotocol/clientInfo": map! { "name": "test", "version": "1" },
        "io.modelcontextprotocol/clientCapabilities": map! {},
    }
}

impl Client {
    fn new(meta: Option<Json>) -> Client {
        let mut server = Command::new(env!("CARGO_BIN_EXE_tvm")).arg("mcp").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        let out = BufReader::new(server.stdout.take().unwrap());
        let (tell, output) = channel();
        std::thread::spawn(move || {
            for line in out.lines() {
                // One message on each line and nothing else.
                if tell.send(Json::parse(&line.unwrap()).unwrap()).is_err() {
                    return;
                }
            }
        });
        let input = server.stdin.take();
        Client { server, input, output, next: 0, meta }
    }
    fn agent() -> Client {
        Client::new(Some(modern("2026-07-28")))
    }
    fn send(&mut self, line: &str) {
        let input = self.input.as_mut().unwrap();
        writeln!(input, "{line}").unwrap();
        input.flush().unwrap();
    }
    fn wait(&mut self) -> Json {
        self.output.recv_timeout(Duration::from_secs(60)).expect("the server is silent")
    }
    /// Sends a request and returns its id.
    fn start(&mut self, method: &str, params: Json) -> i64 {
        self.next += 1;
        let Json::Map(mut params) = params else { panic!() };
        params.extend(self.meta.clone().map(|m| ("_meta".to_string(), m)));
        let request = map! { "jsonrpc": "2.0", "id": self.next, "method": method, "params": Json::Map(params) };
        self.send(&request.to_string());
        self.next
    }
    fn ask_for_all(&mut self, method: &str, params: Json) -> Json {
        let id = self.start(method, params);
        let m = self.wait();
        assert_eq!((&m["id"], m["jsonrpc"].str()), (&Json::Int(id), Some("2.0")), "{m}");
        m
    }
    fn ask(&mut self, method: &str, params: Json) -> Json {
        let m = self.ask_for_all(method, params);
        let result = m.get("result").unwrap_or_else(|| panic!("{method}: {m}")).clone();
        if self.meta.is_some() {
            assert_eq!(result["resultType"].str(), Some("complete"));
            assert_eq!(result["_meta"]["io.modelcontextprotocol/serverInfo"]["name"].str(), Some("truemcpkit"));
        }
        result
    }
    /// The text, the data and whether it is an error.
    fn call(&mut self, tool: &str, arguments: Json) -> (String, Json, bool) {
        let r = self.ask("tools/call", map! { "name": tool, "arguments": arguments });
        assert_eq!((r["content"].list().len(), r["content"][0]["type"].str()), (1, Some("text")));
        (r["content"][0]["text"].str().unwrap().into(), r["structuredContent"].clone(), r["isError"] == Json::Bool(true))
    }
    fn leave(mut self) {
        self.input = None;
        assert!(self.server.wait().unwrap().success());
    }
}

#[test]
fn an_agent_writes_a_function() {
    let mut c = Client::agent();
    let found = c.ask("server/discover", map! {});
    assert_eq!(found["supportedVersions"], Json::from(vec!["2026-07-28"]));
    assert!(found["capabilities"].get("tools").is_some() && found["ttlMs"].int().is_some() && found["cacheScope"].str() == Some("public"));
    let instructions = found["instructions"].str().unwrap().to_string();
    let tools = c.ask("tools/list", map! {});
    let names: Vec<_> = tools["tools"].list().iter().map(|t| t["name"].str().unwrap()).collect();
    assert_eq!(names, ["check", "run", "types", "explain", "book"]);
    assert!(tools["tools"].list().iter().all(|t| t["inputSchema"]["type"].str() == Some("object") && t["description"].str().is_some()));

    // The example that the server itself gives has to work.
    let from = instructions.find("(fn:").unwrap();
    let example = &instructions[from..instructions.find("\nTypes").unwrap()];
    assert_eq!(c.call("run", map! { "code": example }).0.lines().next(), Some("70 : int8 [0..100]"));

    // A mistake comes with a repair that works when applied as told.
    let code = "(fn:средний str:s (let (uint32:sum 0) (for i 0 (len s) (set sum (+ sum (at s i)))) (/ sum (len s))))";
    let mut code = code.replace("средний", "average");
    for _ in 0..2 {
        let (text, data, failed) = c.call("check", map! { "code": code.clone() });
        assert!(!failed && data["ok"] == Json::Bool(false), "{text}");
        let repair = &data["mistakes"][0]["repairs"][0];
        let (old, new) = (repair["replace"].str().unwrap(), repair["with"].str().unwrap());
        assert!(text.contains("  repair: ") && data["mistakes"][0]["meaning"].str().is_some() && data["mistakes"][0]["line"] == Json::Int(1));
        code = code.replacen(old, new, 1);
    }
    assert_eq!(c.call("check", map! { "code": code.clone() }).1, map! { "ok": true, "mistakes": Vec::<Json>::new() }, "{code}");
    let run = |s: &str| map! { "code": code.clone(), "function": "average", "arguments": vec![s] };
    let (text, data, failed) = c.call("run", run("ab"));
    assert_eq!((data["value"].int(), failed), (Some(97), false), "{text}");
    assert_eq!(c.call("run", run("")).1["value"].int(), Some(0));
    c.leave();
}

#[test]
fn running_code() {
    let mut c = Client::agent();
    let mut run = |code: &str, function: &str, arguments: Vec<Json>| c.call("run", map! { "code": code, "function": function, "arguments": arguments });
    let (_, data, _) = run("(fn:f bool:b int8[]:a (if b (type:int16[] -1 300) a))", "f", vec![false.into(), vec![7i64, -8].into()]);
    assert_eq!((data["value"].to_string().as_str(), data["type"].str()), ("[7,-8]", Some("int16[]")));
    assert_eq!(run("(fn:f uint8:n (type:str \"№\" n))", "f", vec![5i64.into()]).1["value"].str(), Some("№5"));
    assert_eq!(run("(fn:f str:t (= t \"да\"))", "f", vec!["да".into()]).1["value"], Json::Bool(true));
    // What the function changes in its arguments is visible.
    let (text, data, _) = run("(fn:f uint8:x bool[]:a (for i 0 (len a) (set (at a i) (= i x))))", "f", vec![1i64.into(), vec![true, false, false].into()]);
    assert_eq!(data["arguments_after"].to_string(), "[1,[false,true,false]]");
    assert!(data["value"].is_null() && text.starts_with("null : nil\nfuel used: "), "{text}");
    let long = run("(fn:f str:a a)", "f", vec![vec![1i64; 5000].into()]).1;
    assert_eq!(long["value"].list().last().unwrap().str(), Some("and 3000 more"));

    let hit = "(struct:p str[..8]:name int[0..9]:hp bool[2]:b) (fn:hit p:x p[]:all (set (at:hp x) 1) (if (> (len all) 0) (at all 0) x))";
    let fox = map! { "hp": 5i64, "name": "Лис", "b": vec![true, false] };
    let (_, data, failed) = run(hit, "hit", vec![fox.clone(), vec![fox.clone()].into()]);
    assert_eq!((data["value"].to_string().as_str(), data["type"].str(), failed), (r#"{"name":"Лис","hp":5,"b":[true,false]}"#, Some("p"), false));
    assert_eq!(data["arguments_after"][0]["hp"].int(), Some(1));
    let (text, _, failed) = run(hit, "hit", vec![map! { "hp": 5i64 }, Json::List(vec![])]);
    assert!(failed && text.contains("argument 1: p:name must be str[..8], but it is null"), "{text}");

    // Everything that goes wrong is explained to the model.
    for (code, function, arguments, why) in [
        ("(fn:f (while true 1))", "f", vec![], "stopped: out of fuel\n  кончилось топливо"),
        ("(fn:f uint8:x (requires (> x 3)) x)", "f", vec![2i64.into()], "break the requires of f"),
        ("(fn:f uint8:x x)", "f", vec![300i64.into()], "value 300 is out of range"),
        ("(fn:f uint8[2]:x 1)", "f", vec!["abc".into()], "argument 1 must be uint8[2], but it is an array of 3"),
        ("(fn:f uint8:x x)", "f", vec!["a".into()], "argument 1 must be uint8, but it is \"a\""),
        ("(fn:f uint8:x x)", "f", vec![], "takes 1 arguments, got 0"),
        ("(fn:f uint8:x x)", "g", vec![], "no such function: f"),
        ("(fn:f uint8:x x)", "main", vec![], "no top-level expressions"),
        ("(fn:f uint8:x (/ 1 x))", "f", vec![1i64.into()], "does not compile\n1:20: cannot prove the divisor"),
        ("(extern nil:print int64:x) (print 5)", "main", vec![], "here it has none"),
    ] {
        let (text, _, failed) = run(code, function, arguments);
        assert!(failed && text.contains(why), "{code}: {text}");
    }
    let (text, _, failed) = c.call("run", map! { "code": "(let (int64:x 0) (while true (set x 1)))", "fuel": 1000 });
    assert!(failed && text.contains("fuel used: 1000 of 1000"), "{text}");
    assert!(c.call("run", map! { "code": "1", "fuel": 999_999_999_999i64 }).2);
    assert!(c.call("run", map! {}).2);
    assert!(c.call("check", map! { "code": "(".repeat(100_000) }).0.contains("the limit is"));
    c.leave();
}

#[test]
fn types_messages_and_the_book() {
    let mut c = Client::agent();
    let code = "(extern int8:ask) (fn:half uint8:n (requires (> n 1)) (ensures (< result n)) (/ n 2)) (fn:bad int8:x (/ x x))";
    let (text, data, failed) = c.call("types", map! { "code": code });
    assert!(!failed && text.contains("(half uint8:n) -> int8 [1..127]\n  requires (> n 1)\n  ensures (< result n)"), "{text}");
    assert_eq!(data["functions"][0].to_string(),
        r#"{"name":"half","parameters":["uint8:n"],"result":"int8 [1..127]","requires":["(> n 1)"],"ensures":["(< result n)"]}"#);
    assert_eq!(data["wants_from_host"][0]["name"].str(), Some("ask"));
    let n = data["variables"].list().iter().find(|v| v["name"].str() == Some("n") && v["column"].int() > Some(80)).unwrap();
    assert_eq!((n["declared"].str(), n["known"].str()), (None, Some("int9 [2..255]")));
    assert!(data["mistakes"][0]["message"].str().unwrap().contains("divisor") && text.contains("mistakes:\n1:"));

    assert!(c.call("explain", map! { "message": "1:5: cannot prove the divisor is not 0; guard it" }).0.contains("делитель"));
    assert!(c.call("explain", map! { "message": "?" }).2);
    let toc = c.call("book", map! {}).0;
    assert!(toc.contains("Массивы\n  Разные значения\n") && toc.contains("Справочник по языку"));
    let (text, _, _) = c.call("book", map! { "query": "Сравнить и найти" });
    assert!(text.starts_with("# Сравнить и найти (text)") && text.contains("(fn:find"));
    assert!(c.call("book", map! { "query": "slice" }).0.contains("(slice "));
    assert!(c.call("book", map! { "query": "xyzzy" }).2);
    c.leave();
}

#[test]
fn both_generations_of_clients() {
    // Without a handshake every request has to name its version.
    let mut c = Client::new(None);
    let refused = c.ask_for_all("tools/list", map! {});
    assert_eq!(refused["error"]["code"], Json::Int(-32602));
    assert!(refused["error"]["message"].str().unwrap().contains("2026-07-28"));
    c.meta = Some(modern("1900-01-01"));
    let e = c.ask_for_all("server/discover", map! {})["error"].clone();
    assert_eq!((e["code"].int(), e["data"].to_string().as_str()), (Some(-32022), r#"{"supported":["2026-07-28"],"requested":"1900-01-01"}"#));
    c.meta = Some(map! { "io.modelcontextprotocol/protocolVersion": "2026-07-28" });
    assert_eq!(c.ask_for_all("tools/list", map! {})["error"]["code"], Json::Int(-32602));
    c.leave();

    for (wanted, given) in [("2025-06-18", "2025-06-18"), ("2025-11-25", "2025-11-25"), ("2020-01-01", "2025-11-25")] {
        let mut c = Client::new(None);
        let hello = c.ask("initialize", map! {
            "protocolVersion": wanted, "capabilities": map! {}, "clientInfo": map! { "name": "old", "version": "1" },
        });
        assert_eq!((hello["protocolVersion"].str(), hello["serverInfo"]["name"].str()), (Some(given), Some("truemcpkit")));
        c.send(r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#);
        assert_eq!(c.ask("ping", map! {}), map! {});
        assert_eq!(c.ask("tools/list", map! {})["tools"].list().len(), 5);
        assert_eq!(c.call("run", map! { "code": "(+ 2 3)" }).0.lines().next(), Some("5 : int4 [5..5]"));
        c.leave();
    }
}

#[test]
fn the_wire_is_kept_clean() {
    let mut c = Client::agent();
    c.send("{broken");
    let m = c.wait();
    assert_eq!((m["error"]["code"].int(), &m["id"]), (Some(-32700), &Json::Null));
    for bad in ["[1]", r#"{"jsonrpc":"2.0","id":null,"method":"ping"}"#, r#"{"jsonrpc":"2.0","id":7}"#] {
        c.send(bad);
        assert_eq!(c.wait()["error"]["code"], Json::Int(-32600), "{bad}");
    }
    c.send("");
    c.send(r#"{"jsonrpc":"2.0","method":"notifications/whatever"}"#);
    assert_eq!(c.ask_for_all("resources/list", map! {})["error"]["code"], Json::Int(-32601));
    assert_eq!(c.ask_for_all("initialize", map! {})["error"]["code"], Json::Int(-32601));
    for (params, why) in [(map! { "name": "shell" }, "Unknown tool: shell"), (map! {}, "name"), (map! { "name": "run", "arguments": 5 }, "object")] {
        let e = c.ask_for_all("tools/call", params)["error"].clone();
        assert!(e["code"] == Json::Int(-32602) && e["message"].str().unwrap().contains(why), "{e}");
    }

    // A hard proof does not hold up the next request, and once cancelled it says
    // nothing more.
    let hard = format!("(fn:f str:s {})", "(if (> (len s) 3) (at s 1) 0) ".repeat(1800));
    let start = Instant::now();
    let slow = c.start("tools/call", map! { "name": "check", "arguments": map! { "code": hard.clone() } });
    assert!(!c.call("check", map! { "code": "1" }).2);
    c.send(&map! { "jsonrpc": "2.0", "method": "notifications/cancelled", "params": map! { "requestId": slow } }.to_string());
    assert!(!c.call("check", map! { "code": "2" }).2);
    assert!(start.elapsed() < Duration::from_secs(4), "{:?}", start.elapsed());
    assert!(c.output.recv_timeout(Duration::from_millis(1500)).is_err());

    // The answers to the last requests still come after the client has closed its end.
    let last = c.start("tools/call", map! { "name": "run", "arguments": map! { "code": "(+ 1 1)" } });
    c.input = None;
    assert_eq!(c.wait()["id"], Json::Int(last));
    assert!(c.server.wait().unwrap().success());
}
