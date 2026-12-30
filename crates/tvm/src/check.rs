//! What the compiler thinks of a script, finished or not.

use crate::source::{Kind, Source};
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, Ordering};
use truelisp::{compile_watched, Error, Pos, Ty, Watch};
use truevm::{Elem, Module};

#[derive(Default)]
pub struct Checked {
    /// All of them, in the order of the source.
    pub mistakes: Vec<Error>,
    /// Declared type and what is known about the value there.
    pub values: HashMap<Pos, (Option<Ty>, Ty)>,
    pub results: HashMap<String, Ty>,
    /// Only for a script without mistakes.
    pub module: Option<Module>,
}

struct Notes<'a>(Checked, &'a AtomicBool);

impl Watch for Notes<'_> {
    const CURIOUS: bool = true;
    fn stopped(&self) -> bool {
        self.1.load(Ordering::Relaxed)
    }
    fn mistake(&mut self, e: &Error) {
        self.0.mistakes.push(e.clone());
    }
    fn value(&mut self, pos: Pos, declared: Option<Ty>, known: Ty) {
        self.0.values.insert(pos, (declared, known));
    }
    fn result(&mut self, function: &str, ty: Ty) {
        self.0.results.insert(function.into(), ty);
    }
}

/// None if `stop` was set before the work was done.
pub fn check(s: &Source, stop: &AtomicBool) -> Option<Checked> {
    let mut notes = Notes(Checked::default(), stop);
    let module = compile_watched(&s.repaired, &mut notes);
    if notes.stopped() {
        return None;
    }
    let mut out = notes.0;
    if let Err(e) = &module {
        out.mistakes.push(e.clone());
    }
    // A function with a mistake is not unknown, and in a damaged piece only the
    // damage is worth reporting.
    let known = |e: &Error| e.msg.strip_prefix("unknown function ").is_some_and(|n| s.functions().any(|(_, f)| f == n));
    let damaged = |e: &Error| s.broken.iter().any(|b| (b.0..b.1).contains(&s.find(e.pos)));
    out.mistakes.retain(|e| !known(e) && !damaged(e));
    out.mistakes.extend(s.broken.iter().map(|b| b.2.clone()));
    out.mistakes.sort_by(|a, b| (a.pos, &a.msg).cmp(&(b.pos, &b.msg)));
    out.mistakes.dedup();
    out.module = module.ok().filter(|_| out.mistakes.is_empty());
    Some(out)
}

/// A replacement for the bytes `start..end` that removes a mistake.
pub struct Fix {
    pub title: String,
    pub start: usize,
    pub end: usize,
    pub text: String,
}

/// Repairs for mistakes where the compiler has said what is missing.
pub fn fixes(s: &Source, checked: &Checked, e: &Error) -> Vec<Fix> {
    let Some(i) = s.starting(s.find(e.pos)) else { return vec![] };
    let (node, text) = (&s.nodes[i], s.str(i));
    let around = |i: usize, title: &str, text: String| Fix { title: title.into(), start: s.nodes[i].start, end: s.nodes[i].end, text };
    if let Some((_, t)) = e.msg.split_once("Use (check:") {
        let ty = t.split(" ..)").next().unwrap_or(t);
        return vec![
            around(i, &format!("Взять ближайшее значение: clamp:{ty}"), format!("(clamp:{ty} {text})")),
            around(i, &format!("Остановиться, если не помещается: check:{ty}"), format!("(check:{ty} {text})")),
        ];
    }
    if e.msg.contains("use (wrap:int64 ..)") {
        return vec![around(i, "Отбросить лишние биты: wrap:int64", format!("(wrap:int64 {text})"))];
    }
    // The rest needs a condition, and a contract has no place for one.
    let ghost = |&l: &usize| matches!(s.head(l), "requires" | "ensures" | "invariant" | "prove");
    let Some(form) = node.up.filter(|_| !s.around(node.start + 1).iter().any(ghost)) else { return vec![] };
    let items = &s.nodes[form].items;
    if e.msg.starts_with("cannot prove the divisor is not 0") && items.len() == 3 && items[2] == i {
        let (op, n) = (s.str(items[0]), s.str(items[1]));
        let text = if node.kind == Kind::Word {
            format!("(if (= {text} 0) 0 {})", s.str(form))
        } else {
            // Every evaluation may give another number, so this one gets a name.
            let taken = |n: &str| s.text.split(|c: char| !c.is_alphanumeric() && c != '-').any(|w| w == n);
            let d = ["d", "by", "divisor"].into_iter().find(|n| !taken(n)).unwrap_or("divisor-2");
            format!("(let ({d} {text}) (if (= {d} 0) 0 ({op} {n} {d})))")
        };
        return vec![around(form, "Проверить делитель: 0, если он равен нулю", text)];
    }
    if e.msg.starts_with("cannot prove the index is inside") && s.head(form) == "at" && items.len() == 3 && items[2] == i && same_again(s, i) {
        let array = s.str(items[1]);
        let can_be = e.msg.split("it can be ").nth(1).unwrap_or("");
        let negative = can_be.split_once('[').map_or(can_be.starts_with("int"), |(_, r)| r.starts_with('-'));
        let below = format!("(< {text} (len {array}))");
        let cond = if negative { format!("(and (>= {text} 0) {below})") } else { below };
        let set = s.nodes[form].up.filter(|&u| s.head(u) == "set" && s.nodes[u].items.get(1) == Some(&form));
        let of = checked.values.get(&s.pos(s.nodes[items[1]].start)).map(|v| v.1);
        let nothing = if matches!(of, Some(Ty::Array { of: Elem::Bool, .. })) { "false" } else { "0" };
        return vec![match set {
            Some(set) => around(set, "Записать, только если индекс внутри массива", format!("(if {cond} {})", s.str(set))),
            None => around(form, &format!("Проверить индекс: {nothing}, если он снаружи"), format!("(if {cond} {} {nothing})", s.str(form))),
        }];
    }
    vec![]
}

/// Whether the prover will know the same number when it sees it again.
fn same_again(s: &Source, i: usize) -> bool {
    match s.nodes[i].kind {
        Kind::Word => true,
        Kind::Text => false,
        Kind::List => {
            matches!(s.head(i), "+" | "-" | "*" | "/" | "%" | "len") && s.nodes[i].items[1..].iter().all(|&x| same_again(s, x))
        }
    }
}
