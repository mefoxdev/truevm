//! `tvm lsp`: the Language Server Protocol over stdin and stdout.
//!
//! The main thread answers at once from the source tree and from what the compiler
//! last said. Every change starts a compilation on a thread of its own and stops
//! the one before it, so a hard proof never holds up an answer.

use crate::book::{self, plain};
use crate::check::{check, fixes, Checked};
use crate::json::Json;
use crate::map;
use crate::source::{Def, Kind, Source, Units};
use std::collections::HashMap;
use std::io::{BufRead, Write};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::time::Duration;
use truelisp::{Error, Ty};

struct Doc {
    version: Json,
    source: Arc<Source>,
    /// Set when the text has changed and its check is no longer wanted.
    stop: Arc<AtomicBool>,
    /// The last finished check, and whether it is of this very text.
    checked: Arc<Checked>,
    current: bool,
}

#[derive(Default)]
struct Shared {
    docs: Mutex<HashMap<String, Doc>>,
    done: Condvar,
}

/// How long an answer may wait for a check that is about to finish.
const PATIENCE: Duration = Duration::from_millis(50);
/// The compiler recurses over the source, a hundred brackets deep at most.
pub const STACK: usize = 16 << 20;
const MAX_MESSAGE: usize = 64 << 20;

fn lock<T>(m: &Mutex<T>) -> MutexGuard<'_, T> {
    m.lock().unwrap_or_else(|e| e.into_inner())
}

fn send(message: Json) {
    let text = message.to_string();
    let mut out = std::io::stdout().lock();
    // If the editor is gone, reading will end soon, too.
    let _ = write!(out, "Content-Length: {}\r\n\r\n{text}", text.len()).and_then(|_| out.flush());
}

/// The next message; None at the end of input.
fn receive(input: &mut impl BufRead) -> Option<Result<Json, String>> {
    let mut length = None;
    loop {
        let mut line = String::new();
        if input.read_line(&mut line).ok()? == 0 {
            return None;
        }
        let line = line.trim_end();
        if line.is_empty() {
            break;
        }
        if let Some((name, value)) = line.split_once(':') {
            if name.eq_ignore_ascii_case("content-length") {
                length = value.trim().parse::<usize>().ok();
            }
        }
    }
    let mut body = vec![0; length.filter(|&n| n <= MAX_MESSAGE)?];
    input.read_exact(&mut body).ok()?;
    Some(String::from_utf8(body).map_err(|e| e.to_string()).and_then(|t| Json::parse(&t)))
}

struct Server {
    shared: Arc<Shared>,
    units: Units,
    /// The client understands symbols inside symbols.
    tree: bool,
}

const NOT_READY: i64 = -32002;
const NO_METHOD: i64 = -32601;
const BAD_REQUEST: i64 = -32600;
const BAD_JSON: i64 = -32700;

pub fn serve() -> std::process::ExitCode {
    let mut server = Server { shared: Arc::default(), units: Units::Utf16, tree: false };
    let (mut ready, mut over) = (false, false);
    let mut input = std::io::stdin().lock();
    while let Some(message) = receive(&mut input) {
        let refuse = |id: Json, code: i64, why: String| {
            send(map! { "jsonrpc": "2.0", "id": id, "error": map! { "code": code, "message": why } });
        };
        let message = match message {
            Ok(m) => m,
            Err(e) => {
                refuse(Json::Null, BAD_JSON, e);
                continue;
            }
        };
        let (Some(method), params) = (message["method"].str(), &message["params"]) else { continue };
        let Some(id) = message.get("id").cloned() else {
            if method == "exit" {
                break;
            }
            if ready {
                server.note(method, params);
            }
            continue;
        };
        let answer = match method {
            "initialize" => {
                ready = true;
                Some(server.initialize(params))
            }
            _ if !ready => {
                refuse(id, NOT_READY, "initialize comes first".into());
                continue;
            }
            _ if over => {
                refuse(id, BAD_REQUEST, "the server is shutting down".into());
                continue;
            }
            "shutdown" => {
                over = true;
                Some(Json::Null)
            }
            _ => server.answer(method, params),
        };
        match answer {
            Some(result) => send(map! { "jsonrpc": "2.0", "id": id, "result": result }),
            None => refuse(id, NO_METHOD, format!("{method} is not supported")),
        }
    }
    if over { std::process::ExitCode::SUCCESS } else { std::process::ExitCode::FAILURE }
}

/// A document as an answer sees it.
struct View {
    s: Arc<Source>,
    checked: Arc<Checked>,
    /// Whether `checked` is about this text, so that its positions are right.
    current: bool,
    units: Units,
}

impl Server {
    fn initialize(&mut self, params: &Json) -> Json {
        let client = &params["capabilities"];
        let utf8 = client["general"]["positionEncodings"].list().iter().any(|e| e.str() == Some("utf-8"));
        self.units = if utf8 { Units::Utf8 } else { Units::Utf16 };
        self.tree = client["textDocument"]["documentSymbol"]["hierarchicalDocumentSymbolSupport"] == Json::Bool(true);
        map! {
            "capabilities": map! {
                "positionEncoding": if utf8 { "utf-8" } else { "utf-16" },
                // The whole text with every change.
                "textDocumentSync": map! { "openClose": true, "change": 1 },
                "hoverProvider": true,
                "definitionProvider": true,
                "documentSymbolProvider": true,
                "signatureHelpProvider": map! { "triggerCharacters": vec!["(", " "] },
                "completionProvider": map! { "triggerCharacters": vec!["(", ":"] },
                "codeActionProvider": map! { "codeActionKinds": vec!["quickfix"] },
            },
            "serverInfo": map! { "name": "truelisp", "version": env!("CARGO_PKG_VERSION") },
        }
    }

    /// Handles a notification.
    fn note(&self, method: &str, params: &Json) {
        let doc = &params["textDocument"];
        let Some(uri) = doc["uri"].str() else { return };
        let text = match method {
            "textDocument/didOpen" => doc["text"].str(),
            "textDocument/didChange" => params["contentChanges"].list().last().and_then(|c| c["text"].str()),
            "textDocument/didClose" => {
                if let Some(doc) = lock(&self.shared.docs).remove(uri) {
                    doc.stop.store(true, Ordering::Relaxed);
                    publish(uri, &Json::Null, vec![]);
                }
                return;
            }
            _ => None,
        };
        let Some(text) = text else { return };
        let (source, stop) = (Arc::new(Source::new(text)), Arc::new(AtomicBool::new(false)));
        let old = lock(&self.shared.docs).remove(uri);
        let checked = old.map_or_else(Arc::default, |old| {
            old.stop.store(true, Ordering::Relaxed);
            old.checked
        });
        let new = Doc { version: doc["version"].clone(), source: source.clone(), stop: stop.clone(), checked, current: false };
        lock(&self.shared.docs).insert(uri.into(), new);

        let (shared, uri, units) = (self.shared.clone(), uri.to_string(), self.units);
        let work = move || {
            let Some(checked) = check(&source, &stop) else { return };
            let mut docs = lock(&shared.docs);
            // Checked under the lock, so an old result cannot follow a new one.
            if stop.load(Ordering::Relaxed) {
                return;
            }
            let Some(doc) = docs.get_mut(&uri) else { return };
            publish(&uri, &doc.version, checked.mistakes.iter().map(|e| diagnostic(&source, e, units)).collect());
            (doc.checked, doc.current) = (Arc::new(checked), true);
            shared.done.notify_all();
        };
        // Without a thread there are no diagnostics, but everything else works.
        let _ = std::thread::Builder::new().stack_size(STACK).spawn(work);
    }

    fn view(&self, params: &Json) -> Option<View> {
        let uri = params["textDocument"]["uri"].str()?;
        let waiting = |docs: &mut HashMap<String, Doc>| docs.get(uri).is_some_and(|d| !d.current);
        let docs = lock(&self.shared.docs);
        let (docs, _) = self.shared.done.wait_timeout_while(docs, PATIENCE, waiting).unwrap_or_else(|e| e.into_inner());
        let doc = docs.get(uri)?;
        Some(View { s: doc.source.clone(), checked: doc.checked.clone(), current: doc.current, units: self.units })
    }

    /// None for a method the server does not have.
    fn answer(&self, method: &str, params: &Json) -> Option<Json> {
        let uri = params["textDocument"]["uri"].clone();
        let at = |v: &View| {
            let p = &params["position"];
            let n = |k: &str| usize::try_from(p[k].int().unwrap_or(0)).unwrap_or(0);
            v.s.place(n("line"), n("character"), v.units)
        };
        let view = self.view(params);
        Some(match method {
            "textDocument/hover" => view.and_then(|v| v.hover(at(&v))).into(),
            "textDocument/definition" => view.and_then(|v| v.definition(at(&v), uri)).into(),
            "textDocument/signatureHelp" => view.and_then(|v| v.signature_help(at(&v))).into(),
            "textDocument/completion" => view.map_or(vec![], |v| v.completion(at(&v))).into(),
            "textDocument/documentSymbol" => view.map_or(vec![], |v| v.symbols(self.tree, uri)).into(),
            "textDocument/codeAction" => view.map_or(vec![], |v| v.actions(&params["range"], uri)).into(),
            _ => return None,
        })
    }
}

fn publish(uri: &str, version: &Json, diagnostics: Vec<Json>) {
    let mut params = vec![("uri".into(), uri.into()), ("diagnostics".into(), diagnostics.into())];
    if !version.is_null() {
        params.push(("version".into(), version.clone()));
    }
    send(map! { "jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": Json::Map(params) });
}

fn range(s: &Source, start: usize, end: usize, units: Units) -> Json {
    let point = |place| {
        let (line, column) = s.position(place, units);
        map! { "line": line, "character": column }
    };
    map! { "start": point(start), "end": point(end) }
}

/// The part of the source to underline for a mistake.
fn extent(s: &Source, e: &Error) -> (usize, usize) {
    let start = s.find(e.pos);
    let Some(i) = s.starting(start) else {
        let next = s.text[start..].chars().next().filter(|&c| c != '\n');
        return (start, start + next.map_or(0, char::len_utf8));
    };
    let node = &s.nodes[i];
    // A form over several lines is shown by its first word.
    let long = s.text[node.start..node.end].contains('\n');
    let first = node.items.first().filter(|_| long || e.msg.contains("never closed"));
    (node.start, first.map_or(if long { start + 1 } else { node.end }, |&f| s.nodes[f].end.min(node.end)))
}

fn diagnostic(s: &Source, e: &Error, units: Units) -> Json {
    let (start, end) = extent(s, e);
    let mut message = e.msg.clone();
    if let Some((what, todo)) = book::explain(&e.msg) {
        message += &format!("\n{}", plain(what));
        message += &todo.map_or(String::new(), |t| format!(": {}", plain(t)));
    }
    map! { "range": range(s, start, end, units), "severity": 1, "source": "truelisp", "message": message }
}

fn code(text: &str) -> String {
    format!("```lisp\n{text}\n```")
}

impl View {
    fn value(&self, i: usize) -> Option<(Option<Ty>, Ty)> {
        let v = self.checked.values.get(&self.s.pos(self.s.nodes[i].start)).filter(|_| self.current)?;
        Some(*v).filter(|v| v.1 != Ty::Never)
    }

    /// `(name type:arg ..) -> type`
    fn signature(&self, form: usize) -> String {
        let s = &self.s;
        let Some(name) = s.function_name(form) else { return String::new() };
        let mut out = format!("({}", s.name(name).0);
        s.params(form).iter().for_each(|&p| out += &format!(" {}", s.str(p)));
        out.push(')');
        let ret = match s.str(name).rsplit_once(':') {
            Some((ty, _)) if s.head(form) == "extern" => Some(ty.to_string()),
            _ => self.checked.results.get(s.name(name).0).filter(|t| **t != Ty::Never).map(Ty::to_string),
        };
        out + &ret.map_or(String::new(), |t| format!(" -> {t}"))
    }

    fn describe(&self, def: Def, used: usize) -> String {
        let s = &self.s;
        match def {
            Def::Fn(form) => {
                let mut top = self.signature(form);
                s.contracts(form).for_each(|c| top += &format!("\n  {}", s.str(c)));
                let from = if s.head(form) == "extern" { "\nфункция хоста" } else { "" };
                format!("{}{from}\n{}", code(&top), s.comment(form))
            }
            Def::Struct(form) => format!("{}\n{}", code(s.str(form)), s.comment(form)),
            Def::Field(f) => {
                let owner = s.nodes[f].up.map_or("", |up| s.head(up).trim_start_matches("struct:"));
                format!("{}\nполе {owner}", code(s.str(f)))
            }
            Def::Var(d) => {
                let (name, declared) = (s.name(d).0, s.str(d).rsplit_once(':').map(|(t, _)| t));
                match (declared, self.value(used)) {
                    (Some(t), Some((_, now))) if now.to_string() != t => {
                        let range = match now {
                            Ty::Int(r) if r.lo == r.hi => format!("равно {}", r.lo),
                            Ty::Int(r) => format!("от {} до {}{}", r.lo, r.hi, if r.nz && r.lo < 0 && r.hi > 0 { ", но не 0" } else { "" }),
                            t => t.to_string(),
                        };
                        format!("{}\nздесь {range}", code(&format!("{t}:{name}")))
                    }
                    (Some(t), _) => code(&format!("{t}:{name}")),
                    (None, Some((_, now))) => format!("{}\nпостоянное значение", code(&format!("{name} : {now}"))),
                    (None, None) => code(name),
                }
            }
        }
    }

    fn hover(&self, at: usize) -> Option<Json> {
        let s = &self.s;
        let i = s.at(at)?;
        let node = &s.nodes[i];
        let is_head = node.up.filter(|&up| s.nodes[up].items.first() == Some(&i));
        // A list speaks for itself only from its brackets.
        if node.kind == Kind::List && at != node.start && at + 1 != node.end {
            return None;
        }
        let mut text = match s.definition(i) {
            Some(def) => self.describe(def, i),
            None if is_head.is_some() => {
                let word = s.str(i);
                let key = word.find(':').map_or(word, |c| &word[..=c]);
                book::form(key).iter().map(|(f, what)| format!("`{f}` — {}\n\n", plain(what))).collect()
            }
            None => String::new(),
        };
        // The value of the whole form for its first word, or of the expression.
        let whole = is_head.filter(|_| !matches!(s.definition(i), Some(Def::Fn(f) | Def::Struct(f)) if Some(f) == node.up));
        if s.definition(i).is_none() || whole.is_some() {
            if let Some((_, ty)) = self.value(whole.unwrap_or(i)).filter(|v| v.1 != Ty::Nil) {
                text = format!("{}\n\nзначение: `{ty}`", text.trim_end());
            }
        }
        let text = text.trim();
        (!text.is_empty()).then(|| map! {
            "contents": map! { "kind": "markdown", "value": text },
            "range": range(s, node.start, node.end, self.units),
        })
    }

    fn definition(&self, at: usize, uri: Json) -> Option<Json> {
        let s = &self.s;
        let i = match s.definition(s.at(at)?)? {
            Def::Var(i) | Def::Field(i) => i,
            Def::Struct(form) => *s.nodes[form].items.first()?,
            Def::Fn(form) => s.function_name(form)?,
        };
        let (name, start) = s.name(i);
        Some(map! { "uri": uri, "range": range(s, start, start + name.len(), self.units) })
    }

    fn signature_help(&self, at: usize) -> Option<Json> {
        let s = &self.s;
        let form = *s.around(at).first()?;
        let head = *s.nodes[form].items.first().filter(|&&h| s.nodes[h].end < at)?;
        // Arguments that are complete; the cursor stands in the next one.
        let nth = s.nodes[form].items[1..].iter().filter(|&&x| s.nodes[x].end < at).count();
        let (label, params, about) = match s.definition(head) {
            Some(Def::Fn(f)) if f != form => {
                let params: Vec<_> = s.params(f).iter().map(|&p| map! { "label": s.str(p) }).collect();
                (self.signature(f), params, s.comment(f))
            }
            Some(_) => return None,
            None => {
                let word = s.str(head);
                let forms = book::form(word.find(':').map_or(word, |c| &word[..=c]));
                let (label, what) = forms.first().filter(|(f, _)| f.starts_with('('))?;
                (label.split("` `").find(|f| f[1..].starts_with(word)).unwrap_or(label).to_string(), vec![], plain(what))
            }
        };
        let last = params.len().saturating_sub(1);
        let (none, active) = (params.is_empty(), nth.min(last));
        let signature = map! { "label": label, "parameters": params, "documentation": about };
        Some(map! {
            "signatures": vec![signature], "activeSignature": 0,
            "activeParameter": if none { 0 } else { active },
        })
    }

    fn completion(&self, at: usize) -> Vec<Json> {
        const FUNCTION: i64 = 3;
        const FIELD: i64 = 5;
        const VARIABLE: i64 = 6;
        const KEYWORD: i64 = 14;
        const TYPE: i64 = 25;
        let s = &self.s;
        let word = s.at(at).filter(|&i| s.nodes[i].end >= at);
        match word.map(|i| s.nodes[i].kind) {
            Some(Kind::Text) => return vec![],
            // Not inside a comment either.
            _ if s.text[..at].rsplit('\n').next().is_some_and(|l| l.contains(';') && !l.contains('"')) => return vec![],
            _ => {}
        }
        let word = word.filter(|&i| s.nodes[i].kind == Kind::Word);
        let start = word.map_or(at, |i| s.nodes[i].start);
        let written = &s.text[start..at];
        let mut out = Vec::new();
        let mut add = |from: usize, name: &str, kind: i64, detail: String, about: String| {
            out.push(map! {
                "label": name, "kind": kind, "detail": detail, "documentation": map! { "kind": "markdown", "value": about },
                "textEdit": map! { "range": range(s, from, at, self.units), "newText": name },
            });
        };
        let types = |add: &mut dyn FnMut(usize, &str, i64, String, String), from: usize| {
            for (form, name) in s.structs() {
                add(from, name, TYPE, "структура".into(), code(s.str(form)));
            }
            for t in book::TYPES {
                let about = book::form(t).first().map_or(String::new(), |(_, what)| plain(what));
                add(from, t, TYPE, "тип".into(), about);
            }
        };
        // After `check:` and the like comes a type, after `fn:` and `int8:` a new name.
        if let Some((kind, _)) = written.split_once(':') {
            if matches!(kind, "type" | "check" | "clamp" | "wrap") {
                types(&mut add, start + kind.len() + 1);
            } else if kind == "at" {
                let mut seen = Vec::new();
                for f in s.structs().flat_map(|(form, _)| s.fields(form)) {
                    let name = s.name(f).0;
                    if !seen.contains(&name) {
                        seen.push(name);
                        add(start + 3, name, FIELD, s.str(f).rsplit_once(':').map_or("", |(t, _)| t).into(), String::new());
                    }
                }
            }
            return out;
        }
        let head = s.text[..start].ends_with('(');
        let mut seen = Vec::new();
        if !head {
            for v in s.scope(start) {
                let name = s.name(v).0;
                if !seen.contains(&name) {
                    seen.push(name);
                    let ty = s.str(v).rsplit_once(':').map(|(t, _)| t.to_string());
                    let ty = ty.or_else(|| self.value(v).map(|(_, t)| t.to_string()));
                    add(start, name, VARIABLE, ty.unwrap_or_default(), String::new());
                }
            }
            types(&mut add, start);
            for w in ["true", "false"] {
                add(start, w, KEYWORD, "bool".into(), String::new());
            }
            return out;
        }
        for (form, name) in s.functions() {
            add(start, name, FUNCTION, self.signature(form), s.comment(form));
        }
        for f in book::FORMS {
            let rows = book::form(f);
            let about = rows.iter().map(|(f, what)| format!("`{f}` — {}\n\n", plain(what))).collect::<String>();
            add(start, f, KEYWORD, rows.first().map_or(String::new(), |r| r.0.replace("` `", " ")), about.trim_end().into());
        }
        out
    }

    fn symbols(&self, tree: bool, uri: Json) -> Vec<Json> {
        const FUNCTION: i64 = 12;
        const INTERFACE: i64 = 11;
        const STRUCT: i64 = 23;
        let s = &self.s;
        let symbol = |(form, name): (usize, &str)| {
            let node = &s.nodes[form];
            let whole = range(s, node.start, node.end, self.units);
            let kind = match s.head(form) {
                "extern" => INTERFACE,
                h if h.starts_with("struct:") => STRUCT,
                _ => FUNCTION,
            };
            if !tree {
                return map! { "name": name, "kind": kind, "location": map! { "uri": uri.clone(), "range": whole } };
            }
            let (name, start) = s.nodes[form].items.first().filter(|_| kind == STRUCT).copied().or(s.function_name(form)).map_or((name, node.start), |w| s.name(w));
            map! {
                "name": name, "kind": kind, "detail": self.signature(form), "range": whole,
                "selectionRange": range(s, start, start + name.len(), self.units),
            }
        };
        let mut all: Vec<_> = s.structs().chain(s.functions()).collect();
        all.sort();
        all.into_iter().map(symbol).collect()
    }

    fn actions(&self, at: &Json, uri: Json) -> Vec<Json> {
        let s = &self.s;
        let place = |p: &Json| {
            let n = |k: &str| usize::try_from(p[k].int().unwrap_or(0)).unwrap_or(0);
            s.place(n("line"), n("character"), self.units)
        };
        let (from, to) = (place(&at["start"]), place(&at["end"]));
        let mut out = Vec::new();
        for e in self.checked.mistakes.iter().filter(|_| self.current) {
            let (start, end) = extent(s, e);
            if to < start || end < from {
                continue;
            }
            for f in fixes(s, &self.checked, e) {
                let edit = map! { "range": range(s, f.start, f.end, self.units), "newText": f.text };
                let changes = Json::Map(vec![(uri.str().unwrap_or("").into(), vec![edit].into())]);
                out.push(map! {
                    "title": f.title, "kind": "quickfix", "diagnostics": vec![diagnostic(s, e, self.units)],
                    "edit": map! { "changes": changes },
                });
            }
        }
        out
    }
}
