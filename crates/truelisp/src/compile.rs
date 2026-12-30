//! Type inference and code generation in one walk.
//!
//! Every integer expression has a range, so the walk proves that arithmetic is
//! exact, arguments fit their parameters and divisors are not zero. Where
//! ranges are not enough, and for contracts, it asks the prover, which also
//! knows how values relate to each other (see `Val::term` and `Gen::facts`).
//!
//! An array is known by its length, its elements only by their type. Its value is
//! a reference, see `ArrayRef`, to one of three places: the registers of a typed
//! variable, which can be changed; the module's data, for constants; the arena,
//! for arrays made while running. The last two never change. A reference to a
//! variable (`Val::view`) is replaced by a copy when it could outlive the variable
//! or see it change, so a program cannot tell references from values.
//!
//! Function result types depend on each other, so the whole program is walked
//! until they stop changing; the code from the last walk is the output.

use crate::prove::{impossible, prove, Budget, Fact, Lin, Sym};
use crate::reader::{read, Expr, Node};
use crate::types::{Range, Ty, MAX, MIN};
use crate::{err, Error, Pos};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use truevm::{ArrayRef, Code, Elem, Func, Module, Op, Sig, Type};

/// Name of the function holding top-level expressions.
pub const MAIN: &str = "main";

const RESERVED: &[&str] = &[
    "fn", "extern", "do", "if", "let", "set", "while", "for", "and", "or", "not", "true", "false",
    "requires", "ensures", "invariant", "prove", "+", "-", "*", "/", "%", "<", "<=", ">", ">=", "=", "!=",
    "at", "len", "slice", "type",
];

/// How many cases the prover may examine: for a required proof, and for an
/// optional one that only sharpens a type.
const EFFORT: u32 = 2000;
const QUICK: u32 = 50;
/// The prover's budget for one compilation, about half a second. Ordinary
/// programs use well under a hundredth of it.
const WORK: u64 = 30_000_000;

#[derive(Clone)]
struct Def<'a> {
    pos: Pos,
    name: String,
    params: Vec<(String, Ty)>,
    /// Declared for hosts. For functions, the best guess so far.
    ret: Cell<Ty>,
    requires: Vec<&'a Expr>,
    ensures: Vec<&'a Expr>,
    body: &'a [Expr],
}

/// A compiled expression.
struct Val {
    ty: Ty,
    reg: u16,
    /// The value as the prover sees it: of an array, its length. Meaningless
    /// for nil.
    term: Lin,
    /// An array that may be the memory of a variable, or a part of it.
    view: bool,
}

struct Var {
    name: String,
    reg: u16,
    /// Declared type; only declared variables can be `set`. An array given as a
    /// parameter counts as declared.
    decl: Option<Ty>,
    /// What is known about the value at this point.
    now: Ty,
    term: Lin,
}

struct Gen<'a, W> {
    watch: &'a mut W,
    fns: &'a [Def<'a>],
    hosts: &'a [Def<'a>],
    writes: &'a Writes,
    module: &'a mut Module,
    literals: &'a mut Literals,
    budget: &'a Budget,
    code: Vec<Op>,
    /// Whether the code so far leaves arrays in the arena.
    grows: bool,
    /// Whether a contract is being evaluated.
    ghostly: bool,
    vars: Vec<Var>,
    next: u16,
    nregs: u16,
    /// Everything known to hold at this point.
    facts: Vec<Fact>,
    syms: Sym,
    /// Symbols standing for products and quotients of unknowns, so that equal
    /// expressions get equal symbols.
    products: BTreeMap<(&'static str, Lin, Lin), Lin>,
}

/// Constant arrays that the module already has: layout and contents to reference.
type Literals = HashMap<(i64, Vec<i64>), i64>;

/// What an editor wants to know about a compilation. For everyone else there is
/// `()`, which costs nothing.
pub trait Watch {
    /// Whether to go on after a mistake and look for more. The result is an error
    /// all the same.
    const CURIOUS: bool = false;
    /// Asked before every proof. Once true, the compilation ends with some error.
    fn stopped(&self) -> bool {
        false
    }
    fn mistake(&mut self, _: &Error) {}
    /// The expression or name at `pos`: its declared type, if it is a variable that
    /// has one, and what is known about its value there. The last call counts.
    fn value(&mut self, _pos: Pos, _declared: Option<Ty>, _known: Ty) {}
    /// The type of a function's result. The last call counts.
    fn result(&mut self, _function: &str, _: Ty) {}
}

impl Watch for () {}

pub fn compile(src: &str) -> Result<Module, Error> {
    compile_watched(src, &mut ())
}

pub fn compile_watched<W: Watch>(src: &str, watch: &mut W) -> Result<Module, Error> {
    // The first mistake, if there was one and we went on.
    let mut failed = None;
    macro_rules! go_on {
        ($result:expr) => {
            match $result {
                Ok(v) => v,
                Err(e) if W::CURIOUS => {
                    watch.mistake(&e);
                    failed.get_or_insert(e);
                    continue;
                }
                Err(e) => return Err(e),
            }
        };
    }
    let forms = read(src)?;
    let (mut fns, mut hosts): (Vec<Def>, Vec<Def>) = (Vec::new(), Vec::new());
    let mut main: Vec<Expr> = Vec::new();
    for f in &forms {
        let d = match f.form() {
            Some((h, rest)) if h == "fn" || h.starts_with("fn:") => go_on!(define(f.pos, h, rest)),
            Some(("extern", rest)) => go_on!(declare(f.pos, rest)),
            _ => {
                main.push(f.clone());
                continue;
            }
        };
        if fns.iter().chain(&hosts).any(|o| o.name == d.name) {
            go_on!(err(f.pos, format!("{} is already defined", d.name)))
        }
        if d.body.is_empty() { &mut hosts } else { &mut fns }.push(d);
    }
    if let Some(first) = main.first() {
        if fns.iter().chain(&hosts).any(|f| f.name == MAIN) {
            return err(first.pos, "top-level expressions cannot be mixed with fn:main");
        }
        let def = Def {
            pos: first.pos, name: MAIN.into(), params: vec![], ret: Cell::new(Ty::Never),
            requires: vec![], ensures: vec![], body: &main,
        };
        fns.push(def);
    }
    let writes = find_writes(&fns);
    // Inside the program callers prove `requires`. A host call cannot, so the
    // VM runs a guard function first.
    let mut guard_of = vec![None; fns.len()];
    let mut guards = Vec::new();
    for (i, f) in fns.iter().enumerate().filter(|(_, f)| !f.requires.is_empty()) {
        guard_of[i] = u16::try_from(fns.len() + guards.len()).ok();
        let node = |s: &str| Expr { pos: f.pos, node: Node::Sym(s.into()) };
        let all = [node("and")].into_iter().chain(f.requires.iter().map(|&e| e.clone())).collect();
        guards.push([Expr { pos: f.pos, node: Node::List(all) }]);
    }
    let guarded: Vec<Def> = fns.iter().filter(|f| !f.requires.is_empty()).cloned().collect();
    for (f, body) in guarded.into_iter().zip(&guards) {
        guard_of.push(None);
        fns.push(Def {
            name: format!("requires:{}", f.name),
            ret: Cell::new(Ty::Never), requires: vec![], ensures: vec![], body, ..f
        });
    }
    // Result types start empty and grow until every function's body agrees with
    // what its callers assumed. Callees go first, so without recursion the
    // second round only confirms the first. With recursion, bounds that still
    // grow after a few rounds jump to the next intN, and extra rounds take back
    // what the jumps overshot.
    const SETTLE: u32 = 8;
    const GIVE_UP: u32 = 300;
    let order = callees_first(&fns);
    let budget = Budget::new(WORK);
    let mut extra = 4;
    let mut round = 0;
    // Functions with mistakes. Their callers see a call that never returns, which
    // causes no mistakes of its own.
    let mut broken = vec![false; fns.len()];
    loop {
        round += 1;
        let mut module = Module {
            hosts: hosts.iter().map(|h| sig(h, h.ret.get())).collect(),
            ..Module::default()
        };
        let mut literals = Literals::new();
        let mut done: Vec<Option<Func>> = fns.iter().map(|_| None).collect();
        let mut grew = None;
        let mut tighter = Vec::new();
        for &i in &order {
            if broken[i] {
                continue;
            }
            let f = &fns[i];
            if watch.stopped() {
                return err(f.pos, "stopped");
            }
            let mut g = Gen {
                watch: &mut *watch, fns: &fns, hosts: &hosts, writes: &writes, module: &mut module,
                literals: &mut literals, budget: &budget, grows: false, ghostly: false,
                code: vec![], vars: vec![], next: 0, nregs: 1,
                facts: vec![], syms: 0, products: BTreeMap::new(),
            };
            let ret = g.function(f);
            let (nregs, code) = (g.nregs, g.code);
            broken[i] = ret.is_err();
            let ret = go_on!(ret.map_err(|mut e| {
                if budget.empty() {
                    e.msg += "\n  note: the program is too hard to verify: the prover's budget \
                              ran out. Shorter functions and contracts between them help";
                } else if round > SETTLE {
                    e.msg += "\n  note: a recursive result keeps growing here; \
                              bound it with (check:TYPE ..), (clamp:TYPE ..) or (wrap:intN ..)";
                }
                e
            }));
            watch.result(&f.name, ret);
            done[i] = Some(Func { sig: sig(f, ret), nregs, guard: guard_of[i], code });
            let old = f.ret.get();
            if !ret.within(old) {
                grew = Some(f);
                let all = old.hull(ret).unwrap_or(ret);
                f.ret.set(match (old, all) {
                    (Ty::Int(old), Ty::Int(all)) if round > SETTLE => Ty::Int(all.widen(old)),
                    _ => all,
                });
            } else if ret != old {
                tighter.push((f, ret));
            }
        }
        if let Some(f) = grew {
            if round == GIVE_UP {
                return err(f.pos, format!("cannot settle the result type of {}", f.name));
            }
            continue;
        }
        // Nothing grew, so every body was compiled against assumptions that
        // hold and this module is sound. Try to tighten it.
        if let Some(e) = failed {
            return Err(e);
        }
        if extra == 0 || tighter.is_empty() {
            module.funcs = done.into_iter().flatten().collect();
            return Ok(module);
        }
        extra -= 1;
        tighter.into_iter().for_each(|(f, ret)| f.ret.set(ret));
    }
}

/// For each function that changes arrays it was given: which parameters.
type Writes = HashMap<String, BTreeSet<usize>>;

/// A function changes an array with `set`, or by passing it on to a function that
/// does.
fn find_writes(fns: &[Def]) -> Writes {
    // For each parameter, those that are passed on to it.
    let mut feeds: HashMap<(&str, usize), Vec<(&str, usize)>> = HashMap::new();
    let mut todo = Vec::new();
    for f in fns {
        let mut touched = Vec::new();
        f.body.iter().for_each(|e| touches(e, &mut Vec::new(), &mut touched));
        for (name, to) in touched {
            let Some(p) = f.params.iter().position(|(n, _)| n == name) else { continue };
            match to {
                None => todo.push((f.name.as_str(), p)),
                Some(callee) => feeds.entry(callee).or_default().push((&f.name, p)),
            }
        }
    }
    let mut out = Writes::new();
    while let Some((f, p)) = todo.pop() {
        if out.entry(f.into()).or_default().insert(p) {
            todo.extend(feeds.remove(&(f, p)).unwrap_or_default());
        }
    }
    out
}

/// Function indexes ordered so that callees come before callers, except within
/// recursion.
fn callees_first(fns: &[Def]) -> Vec<usize> {
    fn calls(e: &Expr, by_name: &HashMap<&str, usize>, out: &mut Vec<usize>) {
        if let Some(items) = e.list() {
            out.extend(items.first().and_then(Expr::sym).and_then(|s| by_name.get(s)));
            items.iter().for_each(|e| calls(e, by_name, out));
        }
    }
    let by_name: HashMap<&str, usize> =
        fns.iter().enumerate().map(|(i, f)| (f.name.as_str(), i)).collect();
    let mut seen = vec![false; fns.len()];
    let mut order = Vec::new();
    // An explicit stack: call chains can be as long as the program.
    let mut stack: Vec<(usize, bool)> = (0..fns.len()).rev().map(|i| (i, false)).collect();
    while let Some((i, callees_done)) = stack.pop() {
        if callees_done {
            order.push(i);
        } else if !std::mem::replace(&mut seen[i], true) {
            stack.push((i, true));
            let mut next = Vec::new();
            fns[i].body.iter().for_each(|e| calls(e, &by_name, &mut next));
            stack.extend(next.into_iter().filter(|&n| !seen[n]).map(|n| (n, false)));
        }
    }
    order
}

fn sig(d: &Def, ret: Ty) -> Sig {
    let params = d.params.iter().map(|(_, t)| t.vm()).collect();
    Sig { name: d.name.clone(), params, ret: ret.vm() }
}

fn check_name(pos: Pos, name: &str) -> Result<String, Error> {
    if name.is_empty() || name.contains(':') || RESERVED.contains(&name) {
        return err(pos, format!("{name:?} cannot be used as a name"));
    }
    Ok(name.into())
}

fn unknown(name: &str) -> String {
    match name.split_once('[').and_then(|(a, i)| Some((a, i.strip_suffix(']')?))) {
        Some((array, i)) => format!("unknown name {name}; an element is written (at {array} {i})"),
        None => format!("unknown name {name}"),
    }
}

/// Splits `type:name`.
fn typed(e: &Expr) -> Result<(String, Ty), Error> {
    match e.sym().and_then(|s| s.rsplit_once(':')) {
        Some((t, name)) => {
            let ty = Ty::parse(t).or_else(|m| err(e.pos, m))?;
            Ok((check_name(e.pos, name)?, ty))
        }
        None => err(e.pos, "expected type:name, for example int12:a"),
    }
}

fn param(e: &Expr) -> Result<(String, Ty), Error> {
    match typed(e)? {
        (_, Ty::Nil) => err(e.pos, "a value cannot have type nil"),
        p => Ok(p),
    }
}

fn params(es: &[Expr]) -> Result<Vec<(String, Ty)>, Error> {
    let mut out: Vec<(String, Ty)> = Vec::new();
    for e in es {
        let p = param(e)?;
        if out.iter().any(|(n, _)| *n == p.0) {
            return err(e.pos, format!("parameter {} is repeated", p.0));
        }
        out.push(p);
    }
    Ok(out)
}

/// `(fn:name type:arg ... body ...)`
fn define<'a>(pos: Pos, head: &str, rest: &'a [Expr]) -> Result<Def<'a>, Error> {
    let Some(name) = head.strip_prefix("fn:") else {
        return err(pos, "a function needs a name: (fn:name type:arg .. body)");
    };
    let is_param = |e: &Expr| e.sym().is_some_and(|s| s.contains(':'));
    let n = rest.iter().position(|e| !is_param(e)).unwrap_or(rest.len());
    let (ps, mut body) = rest.split_at(n);
    let (mut requires, mut ensures) = (Vec::new(), Vec::new());
    while let Some((e, (kind @ ("requires" | "ensures"), clauses))) =
        body.first().and_then(|e| Some((e, e.form()?)))
    {
        if clauses.is_empty() {
            return err(e.pos, format!("{kind} needs a condition"));
        }
        if kind == "requires" { &mut requires } else { &mut ensures }.extend(clauses);
        body = &body[1..];
    }
    if let Some(e) = ps.iter().find(|e| e.sym().is_some_and(|s| s.ends_with(":result"))) {
        return err(e.pos, "result names the function's result, not a parameter");
    }
    if body.is_empty() {
        return err(pos, format!("function {name} has no body"));
    }
    let params = params(ps)?;
    Ok(Def { pos, name: check_name(pos, name)?, params, ret: Cell::new(Ty::Never), requires, ensures, body })
}

/// `(extern type:name type:arg ...)`
fn declare(pos: Pos, rest: &[Expr]) -> Result<Def<'_>, Error> {
    let Some((head, ps)) = rest.split_first() else {
        return err(pos, "expected (extern type:name type:arg ..)");
    };
    if let Some(e) = ps.iter().find(|e| e.list().is_some()) {
        return err(e.pos, "extern cannot have contracts: the compiler does not see host code");
    }
    let (name, ret) = typed(head)?;
    let params = params(ps)?;
    if ret.is_array() {
        return err(head.pos, "extern cannot return an array: the host only reads arrays, it does not make them");
    }
    Ok(Def { pos, name, params, ret: Cell::new(ret), requires: vec![], ensures: vec![], body: &[] })
}

/// The variable that an array, or a slice of one, belongs to.
fn owner(e: &Expr) -> Option<&str> {
    match e.form() {
        Some(("slice", [array, ..])) => owner(array),
        _ => e.sym(),
    }
}

/// The argument number of a function that a variable was passed to.
type PassedTo<'e> = Option<(&'e str, usize)>;

/// Collects variables that `e` may change but does not itself declare: those it
/// assigns, and those it passes to a function, which may change an array.
fn touches<'e>(e: &'e Expr, local: &mut Vec<&'e str>, out: &mut Vec<(&'e str, PassedTo<'e>)>) {
    let Some(items) = e.list() else { return };
    let depth = local.len();
    let free = |local: &[&str], name: &str| !local.contains(&name);
    match e.form() {
        Some(("set", [target, value])) => {
            let name = match target.form() {
                Some(("at", [array, index])) => {
                    touches(index, local, out);
                    array.sym()
                }
                _ => target.sym(),
            };
            out.extend(name.filter(|n| free(local, n)).map(|n| (n, None)));
            touches(value, local, out);
        }
        Some(("let", [binds, body @ ..])) => {
            for pair in binds.list().unwrap_or(&[]).chunks(2) {
                pair[1..].iter().for_each(|e| touches(e, local, out));
                if let Some(s) = pair[0].sym() {
                    local.push(s.rsplit(':').next().unwrap_or(s));
                }
            }
            body.iter().for_each(|e| touches(e, local, out));
        }
        Some((f, args)) if !RESERVED.contains(&f) => {
            for (k, x) in args.iter().enumerate() {
                out.extend(owner(x).filter(|n| free(local, n)).map(|n| (n, Some((f, k)))));
                touches(x, local, out);
            }
        }
        _ => items.iter().for_each(|e| touches(e, local, out)),
    }
    local.truncate(depth);
}

/// Contracts are evaluated by the prover, so they may only contain pure
/// arithmetic and logic.
fn pure(e: &Expr) -> Result<(), Error> {
    const ALLOWED: &[&str] =
        &["+", "-", "*", "/", "%", "<", "<=", ">", ">=", "=", "!=", "and", "or", "not", "len"];
    match e.form() {
        Some(("at", _)) => {
            err(e.pos, INSIDE)
        }
        Some((op, args)) if ALLOWED.contains(&op) => args.iter().try_for_each(pure),
        None if e.list().is_none() => Ok(()),
        _ => err(e.pos, format!("{e} cannot be used in a contract, only arithmetic and logic")),
    }
}

/// Splits leading `(invariant ..)` forms from a loop body.
fn invariants(mut body: &[Expr]) -> (Vec<&Expr>, &[Expr]) {
    let mut out = Vec::new();
    while let Some(("invariant", clauses)) = body.first().and_then(Expr::form) {
        out.extend(clauses);
        body = &body[1..];
    }
    (out, body)
}

fn inside(t: &Lin, r: Range) -> Fact {
    Fact::And(vec![Fact::le(&Lin::num(r.lo), t), Fact::le(t, &Lin::num(r.hi))])
}

fn is_true(t: &Lin) -> Fact {
    Fact::le(&Lin::num(1), t)
}

/// Possible lengths of `T[]`.
const ANY_LEN: Range = Range { lo: 0, hi: ArrayRef::MAX_LEN as i128, nz: false };

/// What text is made of.
const BYTE: Elem = Elem::Int { lo: 0, hi: 255 };

const INSIDE: &str = "a contract cannot look inside an array: only the type of its elements is known";

/// How many characters the numbers of a range take in decimal.
fn digits(r: Range) -> Range {
    let of = |v: i128| v.to_string().len() as i128;
    let least = if r.lo > 0 { of(r.lo) } else if r.hi < 0 { of(r.hi) } else { 1 };
    Range::new(least, of(r.lo).max(of(r.hi)))
}

type State = Vec<(Ty, Lin)>;

/// Registers to compare: two numbers, or whether two arrays are the same.
enum Sides {
    Numbers(u16, u16),
    Arrays(u16),
}

impl<'a, W: Watch> Gen<'a, W> {
    fn function(&mut self, f: &Def) -> Result<Ty, Error> {
        for (name, ty) in &f.params {
            let reg = self.alloc(f.pos)?;
            let term = self.fresh(*ty);
            let decl = ty.is_array().then_some(*ty);
            self.vars.push(Var { name: name.clone(), reg, decl, now: *ty, term });
        }
        for e in &f.requires {
            if !self.assume(e)? || impossible(&self.facts, EFFORT, self.budget) {
                return err(e.pos, format!("requires can never hold: {e}"));
            }
        }
        // Callees use the registers above their arguments, so a place for the mark
        // must be found before the body.
        let mark = self.alloc(f.pos)?;
        let v = self.body(f.pos, f.body, None)?;
        if v.ty.is_array() || self.grows {
            self.emit(f.pos, match v.ty.is_array() {
                true => Op::new(Code::Keep, v.reg, mark, 0),
                false => Op::new(Code::Release, mark, 0, 0),
            })?;
            self.insert(f.pos, 0, Op::new(Code::Mark, mark, 0, 0))?;
        }
        self.emit(f.pos, Op::new(Code::Ret, v.reg, 0, 0))?;
        if v.ty == Ty::Never {
            return Ok(v.ty);
        }
        if v.ty != Ty::Nil {
            let name = "result".into();
            self.vars.push(Var { name, reg: v.reg, decl: None, now: v.ty, term: v.term });
        }
        for e in &f.ensures {
            self.must(e.pos, e, "ensures")?;
        }
        Ok(if v.ty == Ty::Nil { v.ty } else { self.vars[self.vars.len() - 1].now })
    }

    /// A new unknown of the given type.
    fn fresh(&mut self, ty: Ty) -> Lin {
        self.syms += 1;
        let t = Lin::sym(self.syms);
        match ty {
            Ty::Int(r) => {
                self.facts.push(inside(&t, r));
                if r.nz {
                    self.facts.push(Fact::eq(&t, &Lin::num(0)).not());
                }
            }
            Ty::Bool => self.facts.push(inside(&t, Range::new(0, 1))),
            Ty::Array { len: Some(n), .. } => return Lin::num(n as i128),
            Ty::Array { len: None, .. } => self.facts.push(inside(&t, ANY_LEN)),
            Ty::Never | Ty::Nil => {}
        }
        t
    }

    /// Variables outside `es` that running them may change.
    fn assigned_in<'e>(&self, es: impl IntoIterator<Item = &'e Expr>) -> Vec<&'e str> {
        let mut out = Vec::new();
        es.into_iter().for_each(|e| touches(e, &mut Vec::new(), &mut out));
        out.retain(|(_, to)| to.is_none_or(|(f, k)| self.changes(f, k)));
        out.into_iter().map(|(n, _)| n).collect()
    }

    /// Whether function `f` changes the array passed as argument `k`.
    fn changes(&self, f: &str, k: usize) -> bool {
        self.writes.get(f).is_some_and(|ps| ps.contains(&k))
    }

    /// Operands and conditions may not assign outer variables, so the order they
    /// run in can never change a result.
    fn no_assignment(&self, es: &[Expr]) -> Result<(), Error> {
        for e in es {
            if let Some(n) = self.assigned_in([e]).first() {
                return err(e.pos, format!("{n} is set inside an operand; do it in a separate step"));
            }
        }
        Ok(())
    }

    /// A bool value that is 1 exactly when `f` holds.
    fn reify(&mut self, f: Fact) -> Lin {
        let t = self.fresh(Ty::Bool);
        let name = self.syms;
        let yes = Fact::And(vec![f.clone(), is_true(&t)]);
        let no = Fact::And(vec![f.not(), is_true(&t).not()]);
        self.facts.push(Fact::Define(name, Box::new(Fact::Or(vec![yes, no]))));
        t
    }

    fn proves(&self, goal: &Fact, effort: u32) -> bool {
        !self.watch.stopped() && prove(&self.facts, goal, effort, self.budget)
    }

    /// Evaluates a contract condition without generating code.
    fn ghost(&mut self, e: &Expr) -> Result<Fact, Error> {
        pure(e)?;
        let code = std::mem::take(&mut self.code);
        let (next, nregs, consts) = (self.next, self.nregs, self.module.consts.len());
        let grows = self.grows;
        self.ghostly = true;
        let fact = self.branch(e, false)?.1;
        self.ghostly = false;
        self.code = code;
        self.grows = grows;
        (self.next, self.nregs) = (next, nregs);
        self.module.consts.truncate(consts);
        Ok(fact)
    }

    /// Takes a condition as given. Returns false if it clearly cannot hold.
    fn assume(&mut self, e: &Expr) -> Result<bool, Error> {
        let f = self.ghost(e)?;
        self.facts.push(f);
        Ok(self.narrow(e, true))
    }

    /// Proves a condition or reports an error at `pos`.
    fn must(&mut self, pos: Pos, e: &Expr, what: &str) -> Result<(), Error> {
        let f = self.ghost(e)?;
        if !self.proves(&f, EFFORT) {
            let wrong = self.proves(&f.not(), EFFORT);
            let verdict = if wrong { "this is false" } else { "cannot prove" };
            return err(pos, format!("{what}: {verdict}: {e}"));
        }
        self.facts.push(f);
        self.narrow(e, true);
        Ok(())
    }

    fn alloc(&mut self, pos: Pos) -> Result<u16, Error> {
        let r = self.next;
        if r == u16::MAX {
            return err(pos, "function needs too many registers");
        }
        self.next += 1;
        self.nregs = self.nregs.max(self.next);
        Ok(r)
    }

    fn dst(&mut self, pos: Pos, dst: Option<u16>) -> Result<u16, Error> {
        dst.map_or_else(|| self.alloc(pos), Ok)
    }

    fn emit(&mut self, pos: Pos, op: Op) -> Result<usize, Error> {
        if self.code.len() == u16::MAX as usize {
            return err(pos, "function is too long");
        }
        self.code.push(op);
        Ok(self.code.len() - 1)
    }

    /// Puts an instruction in front of the one at `at`. No jump leads from `at` or
    /// beyond to code before it, and jumps to `at` itself from before it now lead
    /// to the new instruction.
    fn insert(&mut self, pos: Pos, at: usize, op: Op) -> Result<(), Error> {
        self.emit(pos, op)?;
        self.code[at..].rotate_right(1);
        for op in &mut self.code[at + 1..] {
            match op.code {
                Code::Jmp | Code::Back => op.a += 1,
                Code::Jz | Code::Jnz => op.b += 1,
                Code::JLt | Code::JLe | Code::JEq | Code::JNe | Code::ForLoop => op.c += 1,
                _ => {}
            }
        }
        Ok(())
    }

    /// Ends a step of a loop: whatever it has put in the arena goes. Returns
    /// whether there was anything.
    fn step(&mut self, pos: Pos, mark: u16) -> Result<bool, Error> {
        if self.grows {
            self.emit(pos, Op::new(Code::Release, mark, 0, 0))?;
        }
        Ok(self.grows)
    }

    /// Points forward jumps at the next instruction.
    fn land(&mut self, jumps: Vec<usize>) {
        let here = self.code.len() as u16;
        for j in jumps {
            let op = &mut self.code[j];
            match op.code {
                Code::Jmp => op.a = here,
                Code::Jz | Code::Jnz => op.b = here,
                _ => op.c = here,
            }
        }
    }

    fn range_index(&mut self, pos: Pos, r: Range) -> Result<u16, Error> {
        let key = (r.lo as i64, r.hi as i64);
        let all = &mut self.module.ranges;
        let i = all.iter().position(|k| *k == key).unwrap_or_else(|| {
            all.push(key);
            all.len() - 1
        });
        u16::try_from(i).or_else(|_| err(pos, "too many distinct ranges"))
    }

    fn load(&mut self, pos: Pos, dst: u16, v: i64) -> Result<(), Error> {
        let op = match i32::try_from(v) {
            Ok(v) => Op::ldi(dst, v),
            Err(_) => Op::new(Code::LdK, dst, self.constant(pos, v)?, 0),
        };
        self.emit(pos, op).map(drop)
    }

    fn constant(&mut self, pos: Pos, v: i64) -> Result<u16, Error> {
        let all = &mut self.module.consts;
        let i = all.iter().position(|k| *k == v).unwrap_or_else(|| {
            all.push(v);
            all.len() - 1
        });
        u16::try_from(i).or_else(|_| err(pos, "too many constants"))
    }

    fn var(&self, name: &str) -> Option<usize> {
        self.vars.iter().rposition(|v| v.name == name)
    }

    fn state(&self) -> State {
        self.vars.iter().map(|v| (v.now, v.term.clone())).collect()
    }

    fn restore(&mut self, state: &State) {
        for (v, (now, term)) in self.vars.iter_mut().zip(state) {
            v.now = *now;
            v.term = term.clone();
        }
    }

    /// Forgets facts about variables a loop body changes.
    fn forget(&mut self, body: &[Expr]) {
        for n in self.assigned_in(body) {
            // Nothing was known about the elements of an array anyway.
            if let Some(i) = self.var(n).filter(|&i| !self.vars[i].now.is_array()) {
                let ty = self.vars[i].decl.unwrap_or(self.vars[i].now);
                self.vars[i].now = ty;
                self.vars[i].term = self.fresh(ty);
            }
        }
    }

    fn body(&mut self, pos: Pos, es: &[Expr], dst: Option<u16>) -> Result<Val, Error> {
        let Some((last, init)) = es.split_last() else { return err(pos, "expected an expression") };
        let mut dead = false;
        for e in init {
            let mark = self.next;
            dead |= self.expr(e, None)?.ty == Ty::Never;
            self.next = mark;
        }
        let v = self.expr(last, dst)?;
        Ok(Val { ty: if dead { Ty::Never } else { v.ty }, ..v })
    }

    fn nil(reg: u16) -> Val {
        Val { ty: Ty::Nil, reg, term: Lin::default(), view: false }
    }

    fn never(reg: u16) -> Val {
        Val { ty: Ty::Never, reg, term: Lin::default(), view: false }
    }

    /// Compiles `e`. The value ends up in `dst` when given, otherwise in a
    /// fresh temporary or the variable itself.
    fn expr(&mut self, e: &Expr, dst: Option<u16>) -> Result<Val, Error> {
        let v = self.expression(e, dst)?;
        if W::CURIOUS {
            let declared = e.sym().and_then(|s| self.vars[self.var(s)?].decl);
            self.watch.value(e.pos, declared, v.ty);
        }
        Ok(v)
    }

    fn expression(&mut self, e: &Expr, dst: Option<u16>) -> Result<Val, Error> {
        let pos = e.pos;
        let (head, args) = match &e.node {
            Node::Int(n) => {
                let reg = self.dst(pos, dst)?;
                self.load(pos, reg, *n)?;
                let n = *n as i128;
                return Ok(Val { ty: Ty::Int(Range::new(n, n)), reg, term: Lin::num(n), view: false });
            }
            Node::Sym(s) if s == "true" || s == "false" => {
                let reg = self.dst(pos, dst)?;
                let n = (s == "true") as i64;
                self.load(pos, reg, n)?;
                return Ok(Val { ty: Ty::Bool, reg, term: Lin::num(n as i128), view: false });
            }
            Node::Str(s) => return self.literal(pos, BYTE, s.bytes().map(i64::from), dst),
            Node::Sym(s) => {
                let Some(i) = self.var(s) else { return err(pos, unknown(s)) };
                let (ty, reg, term) = (self.vars[i].now, self.vars[i].reg, self.vars[i].term.clone());
                if let Some(d) = dst.filter(|d| *d != reg) {
                    self.emit(pos, Op::new(Code::Mov, d, reg, 0))?;
                }
                return Ok(Val { ty, reg: dst.unwrap_or(reg), term, view: ty.is_array() });
            }
            Node::List(_) => match e.form() {
                Some(f) => f,
                None => return err(pos, "expected (name ..)"),
            },
        };
        match head {
            "+" | "-" | "*" | "/" | "%" => self.arith(e, dst, false),
            "<" | "<=" | ">" | ">=" | "=" | "!=" => self.compare(pos, head, args, dst),
            "and" | "or" | "not" => {
                let d = self.dst(pos, dst)?;
                let (f, fact) = self.branch(e, false)?;
                self.load(pos, d, 1)?;
                let end = self.emit(pos, Op::new(Code::Jmp, 0, 0, 0))?;
                self.land(f);
                self.load(pos, d, 0)?;
                self.land(vec![end]);
                Ok(Val { ty: Ty::Bool, reg: d, term: self.reify(fact), view: false })
            }
            "do" => self.body(pos, args, dst),
            "if" => self.if_(pos, args, dst),
            "let" => self.let_(pos, args, dst),
            "set" => self.set(pos, args),
            "at" => self.at(pos, args, dst),
            "len" => self.len(pos, args, dst),
            "slice" => self.slice(pos, args, dst),
            "prove" => {
                let [x] = args else { return err(pos, "prove needs one condition") };
                self.must(pos, x, "prove")?;
                Ok(Self::nil(self.dst(pos, dst)?))
            }
            "requires" | "ensures" => {
                err(pos, format!("{head} must come right after the parameters of a function"))
            }
            "invariant" => err(pos, "invariant must come first in the body of a loop"),
            "while" => self.while_(pos, args),
            "for" => self.for_(pos, args),
            _ if head.contains(':') => self.convert(pos, head, args, dst),
            _ => self.call(pos, head, args, dst),
        }
    }

    fn int(
        &mut self, e: &Expr, modular: bool, dst: Option<u16>,
    ) -> Result<(Option<Range>, u16, Lin), Error> {
        let arith = matches!(e.form(), Some(("+" | "-" | "*", _)));
        let v = if modular && arith { self.arith(e, dst, true)? } else { self.expr(e, dst)? };
        match v.ty {
            Ty::Int(x) => Ok((Some(x), v.reg, v.term)),
            Ty::Never => Ok((None, v.reg, v.term)),
            t @ Ty::Array { .. } => {
                err(e.pos, format!("expected an integer, found an array, {t}: take an element with (at {e} i) or its length with (len {e})"))
            }
            t => err(e.pos, format!("expected an integer, found {t}")),
        }
    }

    /// The term for `a op b`, where `out` is the range of the result. The
    /// prover is linear, so other operations become symbols with facts.
    fn combine(&mut self, op: &str, (a, ra): (&Lin, Range), (b, rb): (&Lin, Range), out: Range) -> Lin {
        let linear = match (op, a.constant(), b.constant()) {
            ("+", ..) => a.plus(b, 1),
            ("-", ..) => a.plus(b, -1),
            ("*", _, Some(k)) => Lin::num(0).plus(a, k),
            ("*", Some(k), _) => Lin::num(0).plus(b, k),
            ("%", _, Some(d)) if d > 0 => {
                let q = self.combine("/", (a, ra), (b, rb), ra.div(rb));
                a.plus(&q, -d)
            }
            _ => None,
        };
        if let Some(t) = linear {
            if op == "%" {
                self.facts.push(inside(&t, out));
            }
            return t;
        }
        let key = match op {
            "*" if a > b => ("*", b.clone(), a.clone()),
            "*" => ("*", a.clone(), b.clone()),
            "/" => ("/", a.clone(), b.clone()),
            "%" => ("%", a.clone(), b.clone()),
            _ => return self.fresh(Ty::Int(out)),
        };
        let t = match self.products.get(&key) {
            Some(t) => t.clone(),
            None => {
                self.syms += 1;
                self.products.insert(key, Lin::sym(self.syms));
                Lin::sym(self.syms)
            }
        };
        self.facts.push(inside(&t, out));
        let zero = Lin::num(0);
        if op == "/" {
            let by = b.constant().filter(|d| *d > 0);
            if let Some((d, back)) = by.and_then(|d| Some((d, zero.plus(&t, d)?))) {
                // Truncation: t*d is within d-1 of a, on the side of zero.
                let slack = Lin::num(d - 1);
                let near = |small: &Lin, big: &Lin| match big.plus(small, -1) {
                    Some(gap) => vec![Fact::le(&zero, &gap), Fact::le(&gap, &slack)],
                    None => vec![],
                };
                let (mut pos, mut neg) = (near(&back, a), near(a, &back));
                pos.push(Fact::le(&zero, a));
                neg.push(Fact::lt(a, &zero));
                self.facts.push(match (ra.lo >= 0, ra.hi < 0) {
                    (true, _) => Fact::And(pos),
                    (_, true) => Fact::And(neg),
                    _ => Fact::Or(vec![Fact::And(pos), Fact::And(neg)]),
                });
            }
        }
        if ra.lo >= 0 && rb.lo >= 1 {
            match op {
                "*" => self.facts.push(Fact::le(a, &t)),
                "/" => self.facts.push(Fact::le(&t, a)),
                _ => self.facts.extend([Fact::le(&t, a), Fact::lt(&t, b)]),
            }
        }
        t
    }

    /// `modular`: the result is about to be wrapped, so int64 overflow in
    /// + - * is harmless (the VM computes modulo 2^64).
    fn arith(&mut self, e: &Expr, dst: Option<u16>, modular: bool) -> Result<Val, Error> {
        let pos = e.pos;
        let Some((op, args)) = e.form() else { return err(pos, "expected (op ..)") };
        self.no_assignment(args)?;
        let zero = [Expr { pos, node: Node::Int(0) }];
        let (first, rest) = match args {
            [x] if op == "-" => (&zero[0], std::slice::from_ref(x)),
            [first, rest @ ..] if !rest.is_empty() => (first, rest),
            _ => return err(pos, format!("{op} needs at least two operands")),
        };
        let mark = self.next;
        let (mut acc, mut ra, mut term) = self.int(first, modular, None)?;
        for (i, x) in rest.iter().enumerate() {
            // A small literal on the right of + or - needs no register.
            let small = match x.node {
                Node::Int(n) if op == "+" => i16::try_from(n).ok(),
                Node::Int(n) if op == "-" => n.checked_neg().and_then(|n| i16::try_from(n).ok()),
                _ => None,
            };
            let (mut y, rb, ty) = match (small, &x.node) {
                (Some(_), Node::Int(n)) => {
                    let n = *n as i128;
                    (Some(Range::new(n, n)), 0, Lin::num(n))
                }
                _ => self.int(x, modular, None)?,
            };
            if matches!(op, "/" | "%") && y.is_some_and(Range::has_zero) {
                if !self.proves(&Fact::eq(&ty, &Lin::num(0)).not(), EFFORT) {
                    return err(
                        x.pos,
                        "cannot prove the divisor is not 0; guard it: (if (= d 0) .. (/ n d))",
                    );
                }
                y = Some(y.and_then(|r| r.without(0)).unwrap_or(Range::new(1, 1)));
            }
            if let (Some(a), Some(b)) = (acc, y) {
                let mut out = match op {
                    "+" => a.add(b),
                    "-" => a.sub(b),
                    "*" => a.mul(b),
                    "/" => a.div(b),
                    _ => a.rem(b),
                };
                term = self.combine(op, (&term, a), (&ty, b), out);
                // The operands may be known to be ordered.
                if op == "-" && out.lo < 0 && out.hi >= 0 && self.proves(&Fact::le(&Lin::num(0), &term), QUICK) {
                    out.lo = 0;
                }
                if out.lo < MIN || out.hi > MAX {
                    if self.proves(&inside(&term, Range::FULL), QUICK) {
                        out = out.meet(Range::FULL).unwrap_or(Range::FULL);
                    } else if modular {
                        out = Range::FULL;
                        term = self.fresh(Ty::Int(out));
                    } else {
                        return err(
                            pos,
                            format!(
                                "result needs int{}, but the widest integer is int64. Narrow the \
                                 operands or use (wrap:int64 ..)",
                                out.bits()
                            ),
                        );
                    }
                }
                acc = Some(out);
            } else {
                acc = None;
            }
            self.next = mark;
            let last = i + 1 == rest.len();
            let d = self.dst(pos, dst.filter(|_| last))?;
            let code = match op {
                "+" => Code::Add,
                "-" => Code::Sub,
                "*" => Code::Mul,
                "/" => Code::Div,
                _ => Code::Rem,
            };
            self.emit(pos, match small {
                Some(n) => Op::new(Code::AddI, d, ra, n as u16),
                None => Op::new(code, d, ra, rb),
            })?;
            ra = d;
        }
        Ok(Val { ty: acc.map_or(Ty::Never, Ty::Int), reg: ra, term, view: false })
    }

    /// Compiles both sides of a comparison. Returns what to compare, with > and
    /// >= turned around, and what the comparison says.
    fn sides(&mut self, pos: Pos, op: &str, args: &[Expr]) -> Result<(Sides, Fact), Error> {
        let [a, b] = args else { return err(pos, format!("{op} needs two operands")) };
        self.no_assignment(args)?;
        let Val { ty: ta, reg: ra, term: xa, .. } = self.expr(a, None)?;
        let Val { ty: tb, reg: rb, term: xb, .. } = self.expr(b, None)?;
        let ordered = !matches!(op, "=" | "!=");
        for (t, e) in [(ta, a), (tb, b)] {
            if t == Ty::Nil || (ordered && (t == Ty::Bool || t.is_array())) {
                return err(e.pos, format!("{op} cannot compare {t}"));
            }
        }
        if ta.hull(tb).is_none() {
            return err(pos, format!("{op} cannot compare {ta} with {tb}"));
        }
        if ta.is_array() && tb.is_array() {
            if self.ghostly {
                return err(pos, INSIDE);
            }
            let r = self.alloc(pos)?;
            self.emit(pos, Op::new(Code::Same, r, ra, rb))?;
            // Equal arrays are equally long; more is not known about them.
            let same = is_true(&self.fresh(Ty::Bool));
            self.facts.push(Fact::Or(vec![same.not(), Fact::eq(&xa, &xb)]));
            return Ok((Sides::Arrays(r), if op == "=" { same } else { same.not() }));
        }
        Ok(match op {
            "<" => (Sides::Numbers(ra, rb), Fact::lt(&xa, &xb)),
            "<=" => (Sides::Numbers(ra, rb), Fact::le(&xa, &xb)),
            ">" => (Sides::Numbers(rb, ra), Fact::lt(&xb, &xa)),
            ">=" => (Sides::Numbers(rb, ra), Fact::le(&xb, &xa)),
            "=" => (Sides::Numbers(ra, rb), Fact::eq(&xa, &xb)),
            _ => (Sides::Numbers(ra, rb), Fact::eq(&xa, &xb).not()),
        })
    }

    fn compare(
        &mut self, pos: Pos, op: &str, args: &[Expr], dst: Option<u16>,
    ) -> Result<Val, Error> {
        let mark = self.next;
        let (sides, fact) = self.sides(pos, op, args)?;
        let (a, b) = match sides {
            Sides::Numbers(a, b) => (a, b),
            Sides::Arrays(same) => {
                let one = self.alloc(pos)?;
                self.load(pos, one, 1)?;
                (same, one)
            }
        };
        self.next = mark;
        let d = self.dst(pos, dst)?;
        let code = match op {
            "<" | ">" => Code::Lt,
            "<=" | ">=" => Code::Le,
            "=" => Code::Eq,
            _ => Code::Ne,
        };
        self.emit(pos, Op::new(code, d, a, b))?;
        Ok(Val { ty: Ty::Bool, reg: d, term: self.reify(fact), view: false })
    }

    /// Compiles a condition that jumps when it equals `when` and falls
    /// through otherwise. Returns the jumps to patch and the condition itself.
    fn branch(&mut self, e: &Expr, when: bool) -> Result<(Vec<usize>, Fact), Error> {
        let pos = e.pos;
        self.no_assignment(std::slice::from_ref(e))?;
        let mark = self.next;
        let out = match e.form() {
            Some((op @ ("<" | "<=" | ">" | ">=" | "=" | "!="), args)) => {
                let (sides, fact) = self.sides(pos, op, args)?;
                let jump = match (sides, op, when) {
                    (Sides::Numbers(a, b), "<" | ">", true) => Op::new(Code::JLt, a, b, 0),
                    (Sides::Numbers(a, b), "<" | ">", false) => Op::new(Code::JLe, b, a, 0),
                    (Sides::Numbers(a, b), "<=" | ">=", true) => Op::new(Code::JLe, a, b, 0),
                    (Sides::Numbers(a, b), "<=" | ">=", false) => Op::new(Code::JLt, b, a, 0),
                    (Sides::Numbers(a, b), ..) if (op == "=") == when => Op::new(Code::JEq, a, b, 0),
                    (Sides::Numbers(a, b), ..) => Op::new(Code::JNe, a, b, 0),
                    (Sides::Arrays(same), ..) if (op == "=") == when => Op::new(Code::Jnz, same, 0, 0),
                    (Sides::Arrays(same), ..) => Op::new(Code::Jz, same, 0, 0),
                };
                (vec![self.emit(pos, jump)?], fact)
            }
            Some(("not", args)) => {
                let [x] = args else { return err(pos, "not needs one operand") };
                let (jumps, fact) = self.branch(x, !when)?;
                (jumps, fact.not())
            }
            Some((op @ ("and" | "or"), args)) => {
                let Some((last, init)) = args.split_last() else {
                    return err(pos, format!("{op} needs operands"));
                };
                // The value that decides the whole form early.
                let stop = op == "or";
                let before = self.state();
                let mut early = Vec::new();
                let mut conds = Vec::new();
                // Later operands only run when no earlier one decided, so what
                // they teach us holds only then.
                let mut learned = Vec::new();
                for x in init {
                    let (jumps, fact) = self.branch(x, stop)?;
                    early.extend(jumps);
                    learned.push(self.facts.len());
                    self.facts.push(if stop { fact.not() } else { fact.clone() });
                    conds.push(fact);
                    self.narrow(x, !stop);
                }
                let (mut out, fact) = self.branch(last, when)?;
                conds.push(fact);
                self.restore(&before);
                for at in learned.into_iter().rev() {
                    let rest = self.facts.split_off(at + 1);
                    let reached = self.facts.pop().unwrap_or(Fact::And(vec![]));
                    if !rest.is_empty() {
                        self.facts.push(Fact::Or(vec![reached.not(), Fact::And(rest)]));
                    }
                }
                if when == stop {
                    out.extend(early);
                } else {
                    self.land(early);
                }
                (out, if stop { Fact::Or(conds) } else { Fact::And(conds) })
            }
            _ => {
                let Val { ty, reg, term, .. } = self.expr(e, None)?;
                if !matches!(ty, Ty::Bool | Ty::Never) {
                    return err(pos, format!("a condition must be bool, found {ty}"));
                }
                let code = if when { Code::Jnz } else { Code::Jz };
                (vec![self.emit(pos, Op::new(code, reg, 0, 0))?], is_true(&term))
            }
        };
        self.next = mark;
        Ok(out)
    }

    /// Learns from `e` having evaluated to `truth`. Returns false when that is
    /// impossible, which makes the guarded code unreachable.
    fn narrow(&mut self, e: &Expr, truth: bool) -> bool {
        if let Some(s @ ("true" | "false")) = e.sym() {
            return (s == "true") == truth;
        }
        let (op, a, b) = match e.form() {
            Some(("not", [x])) => return self.narrow(x, !truth),
            Some(("and", xs)) if truth || xs.len() == 1 => {
                return xs.iter().all(|x| self.narrow(x, truth));
            }
            Some(("or", xs)) if !truth || xs.len() == 1 => {
                return xs.iter().all(|x| self.narrow(x, truth));
            }
            Some((op, [a, b])) => (op, a, b),
            _ => return true,
        };
        let (op, a, b) = match (op, truth) {
            ("<", true) | (">=", false) => ("<", a, b),
            (">", true) | ("<=", false) => ("<", b, a),
            ("<=", true) | (">", false) => ("<=", a, b),
            (">=", true) | ("<", false) => ("<=", b, a),
            ("=", true) | ("!=", false) => ("=", a, b),
            ("!=", true) | ("=", false) => ("!=", a, b),
            _ => return true,
        };
        let (Some(x), Some(y)) = (self.known(a), self.known(b)) else { return true };
        let (x2, y2) = match op {
            "=" => (x.meet(y), y.meet(x)),
            "!=" => (
                if y.lo == y.hi { x.without(y.lo) } else { Some(x) },
                if x.lo == x.hi { y.without(x.lo) } else { Some(y) },
            ),
            _ => {
                let gap = (op == "<") as i128;
                (x.meet(Range::new(MIN, y.hi - gap)), y.meet(Range::new(x.lo + gap, MAX)))
            }
        };
        let (Some(x2), Some(y2)) = (x2, y2) else { return false };
        for (e, r) in [(a, x2), (b, y2)] {
            if let Some(i) = e.sym().and_then(|s| self.var(s)) {
                self.vars[i].now = Ty::Int(r);
            }
        }
        true
    }

    /// Range of a literal or an integer variable.
    fn known(&self, e: &Expr) -> Option<Range> {
        match &e.node {
            Node::Int(n) => Some(Range::new(*n as i128, *n as i128)),
            Node::Sym(s) => match self.vars[self.var(s)?].now {
                Ty::Int(r) => Some(r),
                _ => None,
            },
            Node::Str(_) | Node::List(_) => None,
        }
    }

    fn if_(&mut self, pos: Pos, args: &[Expr], dst: Option<u16>) -> Result<Val, Error> {
        let (cond, yes, no) = match args {
            [c, y] => (c, y, None),
            [c, y, n] => (c, y, Some(n)),
            _ => return err(pos, "expected (if condition then else)"),
        };
        let d = self.dst(pos, dst)?;
        let mark = self.next;
        let (to_else, fact) = self.branch(cond, false)?;
        let before = self.state();
        let base = self.facts.len();
        // For each path that completes: its value, variables and facts.
        let mut paths: Vec<(Val, State, Vec<Fact>)> = Vec::new();
        let mut exit = Vec::new();
        if self.narrow(cond, true) {
            self.facts.push(fact.clone());
            let v = self.expr(yes, Some(d))?;
            self.next = mark;
            let facts = self.facts.split_off(base);
            if v.ty != Ty::Never {
                paths.push((v, self.state(), facts));
            }
            if no.is_some() {
                exit.push(self.emit(pos, Op::new(Code::Jmp, 0, 0, 0))?);
            }
        }
        self.land(to_else);
        self.restore(&before);
        if self.narrow(cond, false) {
            self.facts.push(fact.not());
            let v = match no {
                Some(e) => self.expr(e, Some(d))?,
                None => Self::nil(d),
            };
            self.next = mark;
            let facts = self.facts.split_off(base);
            if v.ty != Ty::Never {
                paths.push((v, self.state(), facts));
            }
        }
        self.land(exit);
        let Some((b, after, mut fb)) = paths.pop() else { return Ok(Self::never(d)) };
        self.restore(&after);
        let Some((a, state, mut fa)) = paths.pop() else {
            self.facts.extend(fb);
            return Ok(b);
        };
        // Both paths complete: either one's facts hold, and whatever differs
        // becomes a new unknown equal to one side or the other.
        let mut either = |g: &mut Self, x: &Lin, y: &Lin| {
            if x == y {
                return x.clone();
            }
            g.syms += 1;
            let t = Lin::sym(g.syms);
            fa.push(Fact::eq(&t, x));
            fb.push(Fact::eq(&t, y));
            t
        };
        for (i, (ty, term)) in state.iter().enumerate() {
            let old = self.vars[i].term.clone();
            self.vars[i].term = either(self, term, &old);
            self.vars[i].now = self.vars[i].now.hull(*ty).unwrap_or(*ty);
        }
        let v = if no.is_none() {
            Self::nil(d)
        } else {
            let Some(ty) = a.ty.hull(b.ty) else {
                return err(pos, format!("branches have different types: {} and {}", a.ty, b.ty));
            };
            Val { ty, reg: d, term: either(self, &a.term, &b.term), view: a.view || b.view }
        };
        self.facts.push(Fact::Or(vec![Fact::And(fa), Fact::And(fb)]));
        Ok(v)
    }

    /// `(let (type:x init  y init ..) body ..)`; only typed names can be set.
    fn let_(&mut self, pos: Pos, args: &[Expr], dst: Option<u16>) -> Result<Val, Error> {
        let Some((binds, body)) = args.split_first() else {
            return err(pos, "expected (let (name value ..) body ..)");
        };
        let Some(binds) = binds.list().filter(|b| b.len() % 2 == 0) else {
            return err(binds.pos, "expected pairs: (let (name value ..) body ..)");
        };
        let d = self.dst(pos, dst)?;
        let (mark, scope) = (self.next, self.vars.len());
        // Whether anything in this form changes an array it did not make.
        let mut changed = None;
        for pair in binds.as_chunks::<2>().0 {
            let [target, init] = pair;
            let (name, decl) = match target.sym() {
                Some(s) if s.contains(':') => param(target).map(|(n, t)| (n, Some(t)))?,
                Some(s) => (check_name(target.pos, s)?, None),
                None => return err(target.pos, "expected a name"),
            };
            let reg = self.alloc(pos)?;
            if let Some(ty @ Ty::Array { of, len }) = decl {
                self.make_array(target.pos, reg, (of, len), init, &name)?;
                let term = self.fresh(ty);
                self.watch.value(target.pos, decl, ty);
                self.vars.push(Var { name, reg, decl, now: ty, term });
                continue;
            }
            let v = self.expr(init, Some(reg))?;
            self.next = reg + 1;
            if v.ty == Ty::Nil {
                return err(init.pos, "this expression has no value");
            }
            if v.view && *changed.get_or_insert_with(|| self.changes_arrays(binds.iter().chain(body))) {
                self.copy(pos, reg, v.ty)?;
            }
            let now = self.fits(init.pos, &v, decl.unwrap_or(v.ty), &name)?;
            self.watch.value(target.pos, decl, now);
            self.vars.push(Var { name, reg, decl, now, term: v.term });
        }
        let mut v = self.body(pos, body, Some(d))?;
        if v.view && self.vars[scope..].iter().any(|x| x.decl.is_some_and(Ty::is_array)) {
            self.copy(pos, d, v.ty)?;
            v.view = false;
        }
        self.vars.truncate(scope);
        self.next = mark;
        Ok(v)
    }

    fn changes_arrays<'e>(&self, es: impl IntoIterator<Item = &'e Expr>) -> bool {
        let array = |n: &str| self.var(n).is_none_or(|i| self.vars[i].now.is_array());
        self.assigned_in(es).into_iter().any(array)
    }

    /// Replaces the array in `reg` by a copy that nothing can change.
    fn copy(&mut self, pos: Pos, reg: u16, ty: Ty) -> Result<(), Error> {
        let Ty::Array { of, .. } = ty else { return Ok(()) };
        self.join(pos, reg, reg, of, 1)
    }

    /// Puts `n` arrays, from register `first` on, together into a new one.
    fn join(&mut self, pos: Pos, dst: u16, first: u16, of: Elem, n: u32) -> Result<(), Error> {
        let c = self.constant(pos, ArrayRef::layout(of, n).0)?;
        self.emit(pos, Op::new(Code::Join, dst, first, c))?;
        self.grows = true;
        Ok(())
    }

    /// An array of constants. It lies in the module's data.
    fn literal(
        &mut self, pos: Pos, of: Elem, values: impl ExactSizeIterator<Item = i64>, dst: Option<u16>,
    ) -> Result<Val, Error> {
        let n = values.len();
        let Some(len) = u32::try_from(n).ok().filter(|&n| n <= ArrayRef::MAX_LEN) else {
            return err(pos, format!("an array can have at most {} elements", ArrayRef::MAX_LEN));
        };
        let layout = ArrayRef::layout(of, len);
        let mut slots = vec![0; layout.slots()];
        for (i, v) in values.enumerate() {
            layout.store(&mut slots, 0, i as i64, v);
        }
        let data = &mut self.module.data;
        let array = *self.literals.entry((layout.0, slots)).or_insert_with_key(|(_, slots)| {
            data.extend(slots);
            layout.at(data.len() - slots.len()).0
        });
        let reg = self.dst(pos, dst)?;
        self.load(pos, reg, array)?;
        let n = n as i128;
        Ok(Val { ty: Ty::array(of, Some(n)), reg, term: Lin::num(n), view: false })
    }

    /// Checks that a value fits a type and returns what is then known of it.
    fn fits(&self, pos: Pos, v: &Val, want: Ty, name: &str) -> Result<Ty, Error> {
        let ty = v.ty;
        if ty.within(want) {
            return Ok(ty);
        }
        if let (Ty::Int(a), Ty::Int(b)) = (ty, want) {
            if self.proves(&inside(&v.term, b), EFFORT) {
                return Ok(Ty::Int(a.meet(b).unwrap_or(b)));
            }
        }
        let hint = match (ty, want) {
            (Ty::Int(_), Ty::Int(_)) => {
                let t = want.vm();
                format!(". Use (check:{t} ..) or (clamp:{t} ..), or test the value first")
            }
            _ => String::new(),
        };
        err(pos, format!("{name} is {want}, but this value can be {ty}{hint}"))
    }

    /// Compiles an array without giving a variable another register. None if the
    /// code does not get that far.
    fn array(&mut self, e: &Expr) -> Result<Option<(u16, Elem, Lin)>, Error> {
        let v = self.expr(e, None)?;
        match v.ty {
            Ty::Array { of, .. } => Ok(Some((v.reg, of, v.term))),
            Ty::Never => Ok(None),
            t => err(e.pos, format!("{e} is {t}, not an array")),
        }
    }

    /// Checks that the elements of an array may be changed.
    fn changeable(&self, e: &Expr, why: &str) -> Result<(), Error> {
        let Some(name) = owner(e) else {
            return err(e.pos, format!("{why}, so it needs an array that has a name: (let (TYPE[n]:name ..) ..)"));
        };
        match self.var(name).map(|i| &self.vars[i]) {
            Some(Var { decl: None, now, .. }) if now.is_array() => err(e.pos, format!(
                "{why}, but {name} is constant; declare it with a type in let to make it settable"
            )),
            _ => Ok(()),
        }
    }

    /// Makes an array that can be changed: with every element equal to `init`, or
    /// a copy of it if it is an array. The elements take the registers right after
    /// `reg`.
    fn make_array(
        &mut self, pos: Pos, reg: u16, (of, len): (Elem, Option<u32>), init: &Expr, name: &str,
    ) -> Result<(), Error> {
        let Some(len) = len else {
            let of = Type::from(of);
            return err(pos, format!("how long is {name}? Write the length, for example {of}[10]:{name}"));
        };
        let v = self.expr(init, None)?;
        match v.ty {
            Ty::Array { of: have, .. } => {
                let (have, need) = (Ty::elem(have), Ty::elem(of));
                if !have.within(need) {
                    return err(init.pos, format!("{name} holds {need}, but this array holds {have}"));
                }
                self.same_length(init.pos, name, len, &v.term, "this array")?;
            }
            _ => drop(self.fits(init.pos, &v, Ty::elem(of), &format!("an element of {name}"))?),
        }
        let layout = ArrayRef::layout(of, len);
        let end = reg as usize + 1 + layout.slots();
        let Some(end) = u16::try_from(end).ok().filter(|&n| n < u16::MAX) else {
            return err(pos, format!(
                "{name} is too big: it takes {} bytes, and all variables of a function together \
                 can take 524 280",
                layout.slots() * 8
            ));
        };
        let c = self.constant(pos, layout.0)?;
        self.emit(pos, Op::new(Code::Array, reg, reg + 1, c))?;
        self.emit(pos, Op::new(if v.ty.is_array() { Code::Copy } else { Code::Fill }, reg, v.reg, 0))?;
        self.next = end;
        self.nregs = self.nregs.max(end);
        Ok(())
    }

    /// Proves that an array has exactly as many elements as `want` needs.
    fn same_length(&self, pos: Pos, want: &str, n: u32, len: &Lin, have: &str) -> Result<(), Error> {
        let n = n as i128;
        let same = match len.constant() {
            Some(have) => have == n,
            None => self.proves(&Fact::eq(len, &Lin::num(n)), EFFORT),
        };
        if same {
            return Ok(());
        }
        let known = len.constant().map_or("not known".into(), |n| n.to_string());
        err(pos, format!("the length of {want} is {n}, but the length of {have} is {known}"))
    }

    /// Compiles the index of an element and proves that it exists.
    fn index(&mut self, e: &Expr, name: &Expr, len: &Lin) -> Result<(u16, bool), Error> {
        let (range, reg, i) = self.int(e, false, None)?;
        let Some(range) = range else { return Ok((reg, false)) };
        let goal = Fact::And(vec![Fact::le(&Lin::num(0), &i), Fact::lt(&i, len)]);
        let known = len.constant().is_some_and(|n| range.lo >= 0 && range.hi < n);
        if !known && !self.proves(&goal, EFFORT) {
            let i = Ty::Int(range);
            if self.proves(&goal.not(), EFFORT) {
                return err(e.pos, format!("the index is always outside {name}: it is {i}"));
            }
            let last = len.constant().map_or(format!("(len {name}) - 1"), |n| (n - 1).to_string());
            return err(e.pos, format!(
                "cannot prove the index is inside {name}: it can be {i}, but must be from 0 to \
                 {last}. Test it first: (if (< i (len {name})) ..)"
            ));
        }
        Ok((reg, true))
    }

    /// `(at array index)`
    fn at(&mut self, pos: Pos, args: &[Expr], dst: Option<u16>) -> Result<Val, Error> {
        let [array, index] = args else { return err(pos, "expected (at array index)") };
        self.no_assignment(args)?;
        if self.ghostly {
            return err(pos, INSIDE);
        }
        let mark = self.next;
        let Some((from, of, len)) = self.array(array)? else { return Ok(Self::never(self.dst(pos, dst)?)) };
        let (i, runs) = self.index(index, array, &len)?;
        self.next = mark;
        let d = self.dst(pos, dst)?;
        self.emit(pos, Op::new(Code::Load, d, from, i))?;
        let ty = Ty::elem(of);
        Ok(if runs { Val { ty, reg: d, term: self.fresh(ty), view: false } } else { Self::never(d) })
    }

    /// `(len array)`
    fn len(&mut self, pos: Pos, args: &[Expr], dst: Option<u16>) -> Result<Val, Error> {
        let [array] = args else { return err(pos, "expected (len array)") };
        self.no_assignment(args)?;
        let mark = self.next;
        let array = self.array(array)?;
        self.next = mark;
        let d = self.dst(pos, dst)?;
        let Some((from, _, term)) = array else { return Ok(Self::never(d)) };
        let range = match term.constant() {
            Some(n) => {
                self.load(pos, d, n as i64)?;
                Range::new(n, n)
            }
            None => {
                self.emit(pos, Op::new(Code::Len, d, from, 0))?;
                ANY_LEN
            }
        };
        Ok(Val { ty: Ty::Int(range), reg: d, term, view: false })
    }

    /// `(slice array from to)`, `to` excluded. The same memory, not a copy.
    fn slice(&mut self, pos: Pos, args: &[Expr], dst: Option<u16>) -> Result<Val, Error> {
        let [array, from, to] = args else { return err(pos, "expected (slice array from to)") };
        self.no_assignment(args)?;
        let mark = self.next;
        let v = self.expr(array, None)?;
        let of = match v.ty {
            Ty::Array { of, .. } => Some(of),
            Ty::Never => None,
            t => return err(array.pos, format!("{array} is {t}, not an array")),
        };
        let first = self.alloc(pos)?;
        let (ra, _, a) = self.int(from, false, Some(first))?;
        self.next = first + 1;
        let second = self.alloc(pos)?;
        let (rb, _, b) = self.int(to, false, Some(second))?;
        self.next = mark;
        let d = self.dst(pos, dst)?;
        let (Some(of), Some(ra), Some(rb)) = (of, ra, rb) else { return Ok(Self::never(d)) };
        let least = if ra.lo >= 0 { Fact::And(vec![]) } else { Fact::le(&Lin::num(0), &a) };
        let (order, most) = (Fact::le(&a, &b), Fact::le(&b, &v.term));
        if !self.proves(&Fact::And(vec![least.clone(), order.clone(), most]), EFFORT) {
            let (ra, rb) = (Ty::Int(ra), Ty::Int(rb));
            if !self.proves(&least, EFFORT) {
                return err(from.pos, format!("cannot prove the slice starts inside {array}: the start can be {ra}"));
            }
            if !self.proves(&order, EFFORT) {
                return err(pos, format!(
                    "cannot prove the slice does not end before it starts: it goes from {ra} to {rb}. Test \
                     it first: (if (<= {from} {to}) ..)"
                ));
            }
            let end = v.term.constant().map_or(format!("(len {array})"), |n| n.to_string());
            return err(to.pos, format!(
                "cannot prove the slice ends inside {array}: the end can be {rb}, but must be at most \
                 {end}. Test it first: (if (<= {to} (len {array})) ..)"
            ));
        }
        self.emit(pos, Op::new(Code::Slice, d, v.reg, first))?;
        let (ty, term) = self.length_known(of, b.plus(&a, -1));
        Ok(Val { ty, reg: d, term, view: v.view })
    }

    /// The type and the length of an array that is `len` long.
    fn length_known(&mut self, of: Elem, len: Option<Lin>) -> (Ty, Lin) {
        let ty = Ty::array(of, len.as_ref().and_then(Lin::constant));
        match len {
            Some(n) if n.constant().is_some() => (ty, n),
            _ => {
                let t = self.fresh(ty);
                self.facts.extend(len.map(|n| Fact::eq(&t, &n)));
                (ty, t)
            }
        }
    }

    /// `(set (at array index) value)`
    fn set_element(&mut self, pos: Pos, place: &[Expr], value: &Expr) -> Result<Val, Error> {
        let [array, index] = place else { return err(pos, "expected (set (at array index) value)") };
        self.no_assignment(std::slice::from_ref(index))?;
        self.no_assignment(std::slice::from_ref(value))?;
        let Some(name) = array.sym() else { return err(array.pos, "expected the name of an array") };
        self.changeable(array, "set changes an element")?;
        let mark = self.next;
        let Some((to, of, len)) = self.array(array)? else { return Ok(Self::never(mark.min(self.nregs - 1))) };
        let (i, runs) = self.index(index, array, &len)?;
        let v = self.expr(value, None)?;
        self.fits(value.pos, &v, Ty::elem(of), &format!("an element of {name}"))?;
        self.emit(pos, Op::new(Code::Store, to, i, v.reg))?;
        self.next = mark;
        let reg = mark.min(self.nregs - 1);
        Ok(if runs && v.ty != Ty::Never { Self::nil(reg) } else { Self::never(reg) })
    }

    fn set(&mut self, pos: Pos, args: &[Expr]) -> Result<Val, Error> {
        let [target, value] = args else { return err(pos, "expected (set name value)") };
        if let Some(("at", place)) = target.form() {
            return self.set_element(target.pos, place, value);
        }
        let Some(i) = target.sym().and_then(|s| self.var(s)) else {
            return err(target.pos, "set needs the name of a variable");
        };
        self.no_assignment(std::slice::from_ref(value))?;
        let (reg, name) = (self.vars[i].reg, self.vars[i].name.clone());
        if self.vars[i].now.is_array() {
            return err(target.pos, format!("{name} is an array; set one element: (set (at {name} i) value)"));
        }
        let Some(decl) = self.vars[i].decl else {
            return err(
                target.pos,
                format!("{name} is constant; declare it with a type in let to make it settable"),
            );
        };
        let v = self.expr(value, Some(reg))?;
        self.vars[i].now = self.fits(value.pos, &v, decl, &name)?;
        self.watch.value(target.pos, Some(decl), self.vars[i].now);
        self.vars[i].term = v.term;
        Ok(if v.ty == Ty::Never { Self::never(reg) } else { Self::nil(reg) })
    }

    /// `(while condition (invariant c) .. body ..)`
    fn while_(&mut self, pos: Pos, args: &[Expr]) -> Result<Val, Error> {
        let Some((cond, body)) = args.split_first().filter(|(_, b)| !b.is_empty()) else {
            return err(pos, "expected (while condition body ..)");
        };
        let (invs, body) = invariants(body);
        for e in &invs {
            self.must(e.pos, e, "invariant before the loop")?;
        }
        self.forget(body);
        for e in &invs {
            self.assume(e)?;
        }
        let mark = self.next;
        let top = self.code.len() as u16;
        let arena = self.alloc(pos)?;
        let grew = std::mem::take(&mut self.grows);
        let mut release = false;
        let (exit, fact) = self.branch(cond, false)?;
        let before = self.state();
        let base = self.facts.len();
        if self.narrow(cond, true) {
            self.facts.push(fact.clone());
            if self.body(pos, body, None)?.ty != Ty::Never {
                for e in &invs {
                    self.must(e.pos, e, "invariant after an iteration")?;
                }
            }
            release = self.step(pos, arena)?;
            self.emit(pos, Op::new(Code::Back, top, 0, 0))?;
        }
        self.next = mark;
        self.land(exit);
        if release {
            self.insert(pos, top as usize, Op::new(Code::Mark, arena, 0, 0))?;
        }
        self.grows |= grew;
        self.facts.truncate(base);
        self.facts.push(fact.not());
        self.restore(&before);
        let reg = mark.min(self.nregs - 1);
        Ok(if self.narrow(cond, false) { Self::nil(reg) } else { Self::never(reg) })
    }

    /// `(for i from to (invariant c) .. body ..)`, `to` excluded; both ends are
    /// evaluated once. Invariants hold for i = from, .., to.
    fn for_(&mut self, pos: Pos, args: &[Expr]) -> Result<Val, Error> {
        let [name, from, to, body @ ..] = args else {
            return err(pos, "expected (for i from to body ..)");
        };
        let Some(s) = name.sym() else { return err(name.pos, "expected a name") };
        let s = check_name(name.pos, s)?;
        self.no_assignment(&args[1..3])?;
        let (invs, body) = invariants(body);
        let mark = self.next;
        let i = self.alloc(pos)?;
        let end = self.alloc(pos)?;
        let (ra, _, a) = self.int(from, false, Some(i))?;
        self.next = end + 1;
        let (rb, _, b) = self.int(to, false, Some(end))?;
        self.next = mark;
        let (Some(ra), Some(rb)) = (ra, rb) else { return Ok(Self::never(i)) };
        if ra.lo >= rb.hi {
            return Ok(Self::nil(i)); // never runs
        }
        self.next = end + 1;
        let var = |r: Range, term: Lin| {
            Var { name: s.clone(), reg: i, decl: None, now: Ty::Int(r), term }
        };
        self.vars.push(var(ra, a.clone()));
        for e in &invs {
            self.must(e.pos, e, "invariant before the loop")?;
        }
        self.vars.pop();
        self.forget(body);
        let before = self.state();
        let base = self.facts.len();
        let arena = self.alloc(pos)?;
        let grew = std::mem::take(&mut self.grows);

        let exit = self.emit(pos, Op::new(Code::JLe, end, i, 0))?;
        let top = self.code.len() as u16;
        let range = Range::new(ra.lo, rb.hi - 1);
        let at = self.fresh(Ty::Int(range));
        self.watch.value(name.pos, None, Ty::Int(range));
        self.facts.extend([Fact::le(&a, &at), Fact::lt(&at, &b)]);
        self.vars.push(var(range, at.clone()));
        for e in &invs {
            self.assume(e)?;
        }
        if self.body(pos, body, None)?.ty != Ty::Never {
            let next = at.plus(&Lin::num(1), 1).unwrap_or_default();
            self.vars.pop();
            self.vars.push(var(Range::new(ra.lo + 1, rb.hi), next));
            for e in &invs {
                self.must(e.pos, e, "invariant after an iteration")?;
            }
        }
        self.vars.pop();
        let release = self.step(pos, arena)?;
        self.emit(pos, Op::new(Code::ForLoop, i, end, top))?;
        self.land(vec![exit]);
        if release {
            self.insert(pos, exit, Op::new(Code::Mark, arena, 0, 0))?;
        }
        self.grows |= grew;

        self.facts.truncate(base);
        self.restore(&before);
        // The loop ends with i = max(from, to).
        let last = Range::new(ra.lo.max(rb.lo), ra.hi.max(rb.hi));
        let at = self.fresh(Ty::Int(last));
        self.facts.extend([Fact::le(&a, &at), Fact::le(&b, &at)]);
        self.facts.push(Fact::Or(vec![Fact::eq(&at, &a), Fact::eq(&at, &b)]));
        self.vars.push(var(last, at));
        for e in &invs {
            self.assume(e)?;
        }
        self.vars.pop();
        self.next = mark;
        Ok(Self::nil(i))
    }

    /// `(type:TYPE part ..)` makes a value of a type: a number or bool that surely
    /// fits, an array of its elements, or text.
    fn make(&mut self, pos: Pos, ty: &str, args: &[Expr], dst: Option<u16>) -> Result<Val, Error> {
        if ty == "array" {
            return err(pos, "an array of what? Write the type of its elements: (type:uint8[] 2 3 5 7)");
        }
        let want = Ty::parse(ty).or_else(|m| err(pos, m))?;
        self.no_assignment(args)?;
        match want {
            _ if ty == "str" => self.text(pos, args, dst),
            Ty::Array { of, len } => {
                if let Some(n) = len.filter(|&n| n as usize != args.len()) {
                    return err(pos, format!("{want} has {n} elements, but {} are given", args.len()));
                }
                self.list(pos, of, args, dst)
            }
            Ty::Nil => err(pos, "there are no values of type nil"),
            _ => {
                let [x] = args else { return err(pos, format!("type:{ty} needs one operand")) };
                let v = self.expr(x, dst)?;
                let ty = self.fits(x.pos, &v, want, "this")?;
                Ok(Val { ty, ..v })
            }
        }
    }

    /// An array of the given elements.
    fn list(&mut self, pos: Pos, of: Elem, args: &[Expr], dst: Option<u16>) -> Result<Val, Error> {
        let (elem, name) = (Ty::elem(of), "an element");
        let constant = |x: &Expr| match (&x.node, elem) {
            (Node::Int(n), Ty::Int(r)) => Range::new(*n as i128, *n as i128).within(r).then_some(*n),
            (Node::Sym(s), Ty::Bool) if s == "true" || s == "false" => Some((s == "true") as i64),
            _ => None,
        };
        if let Some(values) = args.iter().map(constant).collect::<Option<Vec<_>>>() {
            return self.literal(pos, of, values.into_iter(), dst);
        }
        let mark = self.next;
        let mut dead = false;
        for x in args {
            let r = self.alloc(pos)?;
            let v = self.expr(x, Some(r))?;
            self.next = r + 1;
            self.fits(x.pos, &v, elem, name)?;
            dead |= v.ty == Ty::Never;
        }
        self.next = mark;
        let d = self.dst(pos, dst)?;
        let c = self.constant(pos, ArrayRef::layout(of, args.len() as u32).0)?;
        self.emit(pos, Op::new(Code::Pack, d, mark, c))?;
        self.grows = true;
        let n = args.len() as i128;
        let v = Val { ty: Ty::array(of, Some(n)), reg: d, term: Lin::num(n), view: false };
        Ok(if dead { Self::never(d) } else { v })
    }

    /// Text put together from other texts and from numbers, written in decimal.
    fn text(&mut self, pos: Pos, args: &[Expr], dst: Option<u16>) -> Result<Val, Error> {
        if args.is_empty() {
            return self.literal(pos, BYTE, [].into_iter(), dst);
        }
        let mark = self.next;
        let mut dead = false;
        let (mut len, mut unknown) = (Some(Lin::num(0)), 0);
        for x in args {
            let r = self.alloc(pos)?;
            let v = self.expr(x, Some(r))?;
            self.next = r + 1;
            let n = match v.ty {
                Ty::Never => {
                    dead = true;
                    continue;
                }
                Ty::Int(range) => {
                    self.emit(x.pos, Op::new(Code::Digits, r, r, 0))?;
                    self.grows = true;
                    self.fresh(Ty::Int(digits(range)))
                }
                t if t.within(Ty::array(BYTE, None)) => v.term,
                Ty::Bool => {
                    return err(x.pos, format!("a bool has no text; choose one: (if {x} \"yes\" \"no\")"));
                }
                t => return err(x.pos, format!("text is made of other texts and numbers, but this is {t}")),
            };
            // Long sums are slow to work with, and no proof needs them.
            unknown += n.constant().is_none() as u32;
            len = len.filter(|_| unknown <= 16).and_then(|sum| sum.plus(&n, 1));
        }
        self.next = mark;
        let d = self.dst(pos, dst)?;
        self.join(pos, d, mark, BYTE, args.len() as u32)?;
        // Longer than any array can be: the VM stops there.
        let len = len.filter(|n| n.constant().is_none_or(|n| n <= ANY_LEN.hi));
        let (ty, term) = self.length_known(BYTE, len);
        Ok(if dead { Self::never(d) } else { Val { ty, reg: d, term, view: false } })
    }

    /// `(wrap:intN x)`, `(clamp:TYPE x)`, `(check:TYPE x)`
    fn convert(
        &mut self, pos: Pos, head: &str, args: &[Expr], dst: Option<u16>,
    ) -> Result<Val, Error> {
        let (kind, ty) = head.split_once(':').unwrap_or((head, ""));
        if kind == "type" {
            return self.make(pos, ty, args, dst);
        }
        if !matches!(kind, "wrap" | "clamp" | "check") {
            return err(pos, format!("unknown form {head}"));
        }
        let Ty::Int(to) = Ty::parse(ty).or_else(|m| err(pos, m))? else {
            return err(pos, format!("{kind} needs an integer type"));
        };
        let [x] = args else { return err(pos, format!("{kind} needs one operand")) };
        self.no_assignment(args)?;
        let mark = self.next;
        let (from, r, t) = self.int(x, kind == "wrap", dst)?;
        self.next = mark;
        let d = self.dst(pos, dst)?;
        let Some(from) = from else { return Ok(Self::never(d)) };
        let fits = from.within(to) || self.proves(&inside(&t, to), QUICK);
        let (op, now) = if fits {
            (Op::new(Code::Mov, d, r, 0), from.meet(to).unwrap_or(to))
        } else if kind == "wrap" {
            let bits = to.bits();
            let op = if to == Range::new(-(1 << (bits - 1)), (1 << (bits - 1)) - 1) {
                Op::new(Code::WrapS, d, r, bits as u16)
            } else if to.lo == 0 && to.hi == (1 << (bits - 1)) - 1 {
                Op::new(Code::WrapU, d, r, bits as u16 - 1)
            } else {
                return err(pos, "wrap needs intN or uintN");
            };
            (op, to)
        } else if kind == "clamp" {
            let now = Range::new(from.lo.clamp(to.lo, to.hi), from.hi.clamp(to.lo, to.hi));
            (Op::new(Code::Clamp, d, r, self.range_index(pos, to)?), now)
        } else {
            let Some(now) = from.meet(to) else {
                return err(pos, format!("this check always fails: the value is {}", Ty::Int(from)));
            };
            (Op::new(Code::Check, d, r, self.range_index(pos, to)?), now)
        };
        if op.code != Code::Mov || d != r {
            self.emit(pos, op)?;
        }
        let same = |x: &Lin| Fact::And(vec![inside(&t, to), Fact::eq(x, &t)]);
        let (low, high) = (Lin::num(to.lo), Lin::num(to.hi));
        let term = if fits {
            t
        } else if kind == "check" {
            self.facts.push(inside(&t, to));
            t
        } else {
            let x = self.fresh(Ty::Int(now));
            let mut below = vec![Fact::lt(&t, &low)];
            let mut above = vec![Fact::lt(&high, &t)];
            if kind == "clamp" {
                below.push(Fact::eq(&x, &low));
                above.push(Fact::eq(&x, &high));
            }
            self.facts.push(Fact::Or(vec![same(&x), Fact::And(below), Fact::And(above)]));
            x
        };
        Ok(Val { ty: Ty::Int(now), reg: d, term, view: false })
    }

    /// Passes an array to parameter `p` of `f`. Returns its length, or None if the
    /// code does not get that far.
    fn pass_array(
        &mut self, x: &Expr, to: u16, want: (Elem, Option<u32>), written: bool, (f, p): (&str, &str),
    ) -> Result<Option<Lin>, Error> {
        let v = self.expr(x, Some(to))?;
        let of = match v.ty {
            Ty::Array { of, .. } => of,
            Ty::Never => return Ok(None),
            t => {
                let want = Ty::Array { of: want.0, len: want.1 };
                return err(x.pos, format!("{p} is {want}, but this value is {t}"));
            }
        };
        let (have, need) = (Ty::elem(of), Ty::elem(want.0));
        if !have.within(need) {
            return err(x.pos, format!("{p} holds {need}, but {x} holds {have}"));
        }
        if written {
            self.changeable(x, &format!("{f} changes {p}"))?;
            if !need.within(have) {
                return err(x.pos, format!(
                    "{f} changes {p} and can put any {need} there, but {x} holds only {have}"
                ));
            }
        }
        if let Some(n) = want.1 {
            self.same_length(x.pos, p, n, &v.term, &x.to_string())?;
        }
        Ok(Some(v.term))
    }

    fn call(
        &mut self, pos: Pos, name: &str, args: &[Expr], dst: Option<u16>,
    ) -> Result<Val, Error> {
        let find = |ds: &[Def]| ds.iter().position(|d| d.name == name);
        let (fns, hosts) = (self.fns, self.hosts);
        let (code, i, f) = match (find(fns), find(hosts)) {
            (Some(i), _) => (Code::Call, i, &fns[i]),
            (_, Some(i)) => (Code::Host, i, &hosts[i]),
            _ => return err(pos, format!("unknown function {name}")),
        };
        if args.len() != f.params.len() {
            let n = f.params.len();
            return err(pos, format!("{name} takes {n} arguments, got {}", args.len()));
        }
        if i > u16::MAX as usize {
            return err(pos, "too many functions");
        }
        self.no_assignment(args)?;
        let mark = self.next;
        let base = self.alloc(pos)?;
        let mut dead = false;
        let mut env = Vec::new();
        for (k, (x, (p, want))) in args.iter().zip(&f.params).enumerate() {
            let r = if k == 0 { base } else { self.alloc(pos)? };
            if let Ty::Array { of, len } = *want {
                let term = self.pass_array(x, r, (of, len), self.changes(name, k), (name, p))?;
                self.next = r + 1;
                dead |= term.is_none();
                let term = term.unwrap_or_default();
                env.push(Var { name: p.clone(), reg: r, decl: None, now: *want, term });
                continue;
            }
            let v = self.expr(x, Some(r))?;
            self.next = r + 1;
            dead |= v.ty == Ty::Never;
            let now = self.fits(x.pos, &v, *want, p)?;
            env.push(Var { name: p.clone(), reg: r, decl: None, now, term: v.term });
        }
        self.emit(pos, Op::new(code, i as u16, base, 0))?;
        self.next = mark;
        let d = self.dst(pos, dst)?;
        if d != base {
            self.emit(pos, Op::new(Code::Mov, d, base, 0))?;
        }
        if dead {
            return Ok(Self::never(d));
        }
        // The contract talks about the callee's names.
        let vars = std::mem::replace(&mut self.vars, env);
        for e in &f.requires {
            self.must(pos, e, &format!("{name} requires"))?;
        }
        let ret = f.ret.get();
        self.grows |= ret.is_array();
        if ret == Ty::Never {
            self.vars = vars;
            return Ok(Self::never(d));
        }
        let mut v = Val { ty: ret, reg: d, term: self.fresh(ret), view: false };
        if v.ty != Ty::Nil {
            let var = Var { name: "result".into(), reg: d, decl: None, now: v.ty, term: v.term.clone() };
            self.vars.push(var);
        }
        for e in &f.ensures {
            self.assume(e)?;
        }
        if v.ty != Ty::Nil {
            v.ty = self.vars[self.vars.len() - 1].now;
        }
        self.vars = vars;
        Ok(v)
    }
}
