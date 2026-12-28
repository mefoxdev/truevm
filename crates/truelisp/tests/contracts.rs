use std::{cell::Cell, rc::Rc};
use truelisp::{compile, Ty};
use truevm::{Host, Instance, Limits, Trap};

fn vm(src: &str) -> Instance {
    let m = compile(src).unwrap_or_else(|e| panic!("{src}\n{e}"));
    Instance::new(m, Host::new(), Limits::default()).unwrap()
}
#[track_caller]
fn ok(src: &str) {
    if let Err(e) = compile(src) {
        panic!("{src}\n{e}");
    }
}
#[track_caller]
fn fails(src: &str, needle: &str) {
    match compile(src) {
        Ok(_) => panic!("compiled: {src}"),
        Err(e) => assert!(e.to_string().contains(needle), "{e}"),
    }
}

const WITHDRAW: &str = "(fn:withdraw uint32:balance uint32:amount
    (requires (<= amount balance)) (ensures (<= result balance)) (- balance amount))";

#[test]
fn example_file_works() {
    let mut v = vm(include_str!("../../../examples/contracts.tl"));
    assert_eq!(v.call("main", &[]), Ok(70));
    assert_eq!(v.call("count-even", &[7]), Ok(4));
}

#[test]
fn callers_must_prove_requires() {
    fails(&format!("{WITHDRAW} (fn:f uint32:a uint32:b (withdraw a b))"), "withdraw requires: cannot prove");
    fails(&format!("{WITHDRAW} (withdraw 1 2)"), "withdraw requires: this is false");
    ok(&format!("{WITHDRAW} (fn:f uint32:a uint32:b (if (< b a) (withdraw a b) 0))"));
    // Also when the callee never returns.
    fails("(fn:spin int8:x (requires (> x 0)) (while true 1)) (spin 0)", "requires");
}

#[test]
fn host_calls_are_checked_at_run_time() {
    let mut v = vm(WITHDRAW);
    assert_eq!(v.call("withdraw", &[5, 3]), Ok(2));
    assert_eq!(v.call("withdraw", &[3, 5]), Err(Trap::Requires("withdraw".into())));
    let mut v = vm("(fn:f int8:a int8:b (requires (!= b 0) (> (/ a b) 1)) (/ a b))");
    assert_eq!(v.call("f", &[9, 0]), Err(Trap::Requires("f".into())));
    assert_eq!(v.call("f", &[9, 3]), Ok(3));
}

#[test]
fn relations_sharpen_types() {
    let m = compile(WITHDRAW).unwrap();
    assert_eq!(Ty::from_vm(m.funcs[0].sig.ret).to_string(), "uint32");
    ok("(fn:f int8:a int8:b (if (!= a b) (/ 100 (- a b)) 0))");
    ok("(fn:f int64:a int64:b (requires (>= a 0) (< b 0)) (+ a b))");
    fails("(fn:f int64:a int64:b (requires (>= a 0) (> b 0)) (+ a b))", "needs int65");
}

#[test]
fn ensures_must_hold_on_every_path() {
    fails("(fn:max int8:a int8:b (ensures (>= result b)) (if (> a 0) a b))", "ensures: cannot prove");
    fails("(fn:f int8:a (ensures (> result a)) (- a 1))", "ensures: this is false");
    ok("(fn:abs int8:a (ensures (>= result 0) (or (= result a) (= result (- a)))) (if (< a 0) (- a) a))");
    ok("(fn:f int16:a (ensures (<= (* result 10) a) (< (- a (* result 10)) 10)) (requires (>= a 0)) (/ a 10))");
    ok("(fn:f int16:a (ensures (= (+ (* (/ a 7) 7) result) a)) (% a 7))");
    ok("(fn:f int16:x (ensures (or (= result x) (= result 0) (= result 9))) (clamp:int[0..9] x))");
}

#[test]
fn recursion_uses_its_own_contract() {
    ok("(fn:f int[0..90]:n (ensures (= result n)) (if (= n 0) 0 (+ 1 (f (- n 1)))))");
    fails(
        "(fn:f int[0..90]:n (ensures (< result n)) (if (= n 0) 0 (check:int[0..90] (+ 1 (f (- n 1))))))",
        "ensures",
    );
}

#[test]
fn loop_invariants() {
    let sum = |inv: &str| {
        format!(
            "(fn:f uint8:n (ensures (= result (* 3 n)))
               (let (uint16:s 0) (for i 0 n {inv} (set s (+ s 3))) s))"
        )
    };
    ok(&sum("(invariant (= s (* 3 i)))"));
    fails(&sum(""), "s is uint16");
    fails(&sum("(invariant (= s (* 2 i)))"), "invariant after an iteration");
    fails(&sum("(invariant (= s (+ 1 i)))"), "invariant before the loop: this is false");
    ok("(fn:f uint8:n (ensures (= result 0))
          (let (uint8:a n  uint8:b 0)
            (while (> a 0) (invariant (= (+ a b) n)) (set a (- a 1)) (set b (+ b 1)))
            (- n b)))");
    // Nothing about the loop variable may leak when the loop does not run.
    fails("(fn:f int8:a int8:b (for i a b (invariant (<= a i)) 1) (prove (<= a b)))", "cannot prove");
}

#[test]
fn facts_do_not_outlive_their_reason() {
    fails("(fn:f int8:a int8:b (if (< a b) 1 2) (prove (< a b)))", "cannot prove");
    fails("(fn:f int8:a int8:b (if (and (!= b 0) (> (/ a b) 1)) 1 2) (prove (!= b 0)))", "cannot prove");
    // a*b >= a is learned only when a > 0 was true.
    fails(
        "(fn:f int8:a int[1..9]:b (if (and (> a 0) (< (* a b) 5)) 1 2) (prove (> (* a b) 0)))",
        "cannot prove",
    );
    fails("(let (int8:x 1  y x) (set x 2) (prove (= x y)))", "this is false");
    fails("(fn:f int8:a (let (int8:x a) (for i 0 3 (set x 0)) (prove (= x a))))", "cannot prove");
    ok("(fn:f int8:a (if (< a 0) (while true 1)) (prove (>= a 0)))");
}

#[test]
fn misuse_is_reported() {
    fails("(fn:f int8:a (requires (> a 5) (< a 3)) a)", "can never hold");
    fails("(fn:f int8:a int8:b (requires (< a b) (< b a)) a)", "can never hold");
    fails("(fn:g 1) (fn:f int8:a (requires (> (g) a)) a)", "cannot be used in a contract");
    fails("(fn:f int8:a (prove (> (check:int[0..5] a) -1)))", "cannot be used in a contract");
    fails("(fn:f int8:result (ensures (= result 1)) 1)", "result names");
    fails("(fn:f int8:a a (requires (> a 0)))", "right after the parameters");
    fails("(for i 0 3 1 (invariant true))", "must come first");
    fails("(extern int8:f int8:a (requires (> a 0)))", "extern cannot have contracts");
}

/// Generates random programs with random claims, keeps the claims the compiler
/// accepts, then runs the program on every input and checks each one for real.
#[test]
fn accepted_claims_are_true() {
    struct Rng(u64);
    impl Rng {
        fn n(&mut self, n: u64) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0 % n
        }
        fn pick<'a>(&mut self, xs: &[&'a str]) -> &'a str {
            xs[self.n(xs.len() as u64) as usize]
        }
    }
    fn expr(r: &mut Rng, vars: &[&str], depth: u32) -> String {
        if depth == 0 || r.n(3) == 0 {
            return if r.n(3) == 0 { (r.n(9) as i64 - 4).to_string() } else { r.pick(vars).into() };
        }
        let (a, b) = (expr(r, vars, depth - 1), expr(r, vars, depth - 1));
        match r.n(9) {
            0..=1 => format!("(+ {a} {b})"),
            2..=3 => format!("(- {a} {b})"),
            4 => format!("(* {a} {b})"),
            5 => format!("({} {a} {})", r.pick(&["/", "%"]), r.pick(&["2", "3", "-2"])),
            6 => format!("({} {a})", r.pick(&["wrap:int3", "clamp:int[-2..3]", "wrap:uint2"])),
            7 => format!("(if {} {a} {b})", cond(r, vars)),
            _ => format!("(g {} {})", r.pick(vars), r.pick(vars)),
        }
    }
    fn cond(r: &mut Rng, vars: &[&str]) -> String {
        let op = r.pick(&["<", "<=", ">", ">=", "=", "!="]);
        let a = r.pick(vars);
        let b = if r.n(3) == 0 { (r.n(7) as i64 - 3).to_string() } else { r.pick(vars).into() };
        let b = if r.n(3) == 0 { format!("(+ {b} {})", r.pick(vars)) } else { b };
        let b = if r.n(6) == 0 { format!("(* {} {})", r.pick(vars), r.pick(vars)) } else { b };
        match r.n(6) {
            0 => format!("(and ({op} {a} {b}) {})", cond(r, vars)),
            1 => format!("(or ({op} {a} {b}) {})", cond(r, vars)),
            2 => format!("(not ({op} {a} {b}))"),
            _ => format!("({op} {a} {b})"),
        }
    }
    // `@k` marks a place for claim k.
    fn stmts(r: &mut Rng, vars: &[&str], depth: u32, marks: &mut usize) -> String {
        let mut out = String::new();
        for _ in 0..1 + r.n(3) {
            let x = r.pick(&["x", "y"]);
            out += &match r.n(if depth == 0 { 2 } else { 5 }) {
                0..=1 => format!("(set {x} (clamp:int5 {})) ", expr(r, vars, 2)),
                2 => {
                    let c = cond(r, vars);
                    let (a, b) = (stmts(r, vars, depth - 1, marks), stmts(r, vars, depth - 1, marks));
                    format!("(if {c} (do {a}) (do {b})) ")
                }
                3 => {
                    let inner = [vars, &["i"]].concat();
                    let (from, to) = (r.pick(&["0", "a", "-1"]), r.pick(&["3", "b", "2"]));
                    let m = *marks;
                    *marks += 1;
                    format!("(for i {from} {to} ?{m}? {}) ", stmts(r, &inner, depth - 1, marks))
                }
                _ => {
                    let m = *marks;
                    *marks += 1;
                    let body = stmts(r, vars, depth - 1, marks);
                    format!("(while (and (< k 4) {}) ?{m}? (set k (clamp:int5 (+ k 1))) {body}) ", cond(r, vars))
                }
            };
            out += &format!("@{marks}@ ");
            *marks += 1;
        }
        out
    }

    let run = |seed: u64| {
        let mut r = Rng(seed);
        let (mut accepted, mut unchecked, mut programs) = (0, 0, 0);
        while programs < 200 {
            let vars = ["a", "b", "x", "y", "k"];
            let mut marks = 0;
            let body = stmts(&mut r, &vars, 2, &mut marks);
            let last = expr(&mut r, &vars, 1);
            let g = "(fn:g int5:p int5:q (ensures (<= result p) (<= result q)) (if (< p q) p q))";
            // `None` claims are left out; `check` also evaluates them at run time.
            let render = |claims: &[Option<String>], check: bool| {
                let mut s = body.clone();
                for (m, c) in claims.iter().enumerate() {
                    let run = c.as_ref().filter(|_| check).map_or(String::new(), |c| format!("(chk {c})"));
                    let (inv, prv) = match c {
                        Some(c) => (format!("(invariant {c}) {run}"), format!("(prove {c}) {run}")),
                        None => Default::default(),
                    };
                    s = s.replace(&format!("?{m}?"), &inv).replace(&format!("@{m}@"), &prv);
                }
                format!(
                    "(extern nil:chk bool:c) {g} (fn:f int3:a int[-2..4]:b
                       (let (int5:x a  int5:y 0  int5:k 0) {s} {last}))"
                )
            };
            let mut claims = vec![None; marks];
            if compile(&render(&claims, false)).is_err() {
                continue;
            }
            programs += 1;
            for m in 0..marks {
                for _ in 0..3 {
                    claims[m] = Some(cond(&mut r, &vars));
                    match compile(&render(&claims, false)) {
                        Ok(_) => {
                            accepted += 1;
                            break;
                        }
                        Err(_) => claims[m] = None,
                    }
                }
            }
            let src = render(&claims, true);
            // The extra calls can push a hard proof over the effort limit.
            let Ok(m) = compile(&src) else {
                unchecked += 1;
                continue;
            };
            let broken = Rc::new(Cell::new(false));
            let flag = broken.clone();
            let host = Host::new().grant("nil:chk bool", move |c| {
                flag.set(flag.get() || c[0] == 0);
                Ok(0)
            });
            let mut v = Instance::new(m, host.unwrap(), Limits::default()).unwrap();
            for a in -4..4 {
                for b in -2..5 {
                    // A result outside the inferred type would trap here.
                    let out = v.call("f", &[a, b]);
                    assert!(out.is_ok() && !broken.get(), "a={a} b={b} {out:?}\n{src}");
                }
            }
        }
        (accepted, unchecked)
    };
    let (accepted, unchecked) = std::thread::scope(|s| {
        let jobs: Vec<_> = (1..=6).map(|n| s.spawn(move || run(0x9E37_79B9_7F4A_7C15u64.wrapping_mul(n)))).collect();
        jobs.into_iter().map(|j| j.join().unwrap()).fold((0, 0), |a, b| (a.0 + b.0, a.1 + b.1))
    });
    println!("{accepted} claims accepted, {unchecked} of 1200 programs not checked");
    assert!(accepted > 1000 && unchecked < 30);
}
