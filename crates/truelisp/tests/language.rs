use truelisp::{compile, Ty};
use truevm::{Code, Func, Host, Instance, Limits, LinkError, Module, Op, Sig, Trap, Type};

fn vm(src: &str) -> Instance {
    let m = compile(src).unwrap_or_else(|e| panic!("{src}\n{e}"));
    Instance::new(m, Host::new(), Limits::default()).unwrap()
}
fn run(src: &str) -> i64 {
    vm(src).call("main", &[]).unwrap()
}
fn ret(src: &str) -> String {
    let m = compile(src).unwrap_or_else(|e| panic!("{src}\n{e}"));
    Ty::from_vm(m.funcs[0].sig.ret).to_string()
}
#[track_caller]
fn fails(src: &str, needle: &str) {
    match compile(src) {
        Ok(_) => panic!("compiled: {src}"),
        Err(e) => assert!(e.to_string().contains(needle), "{e}"),
    }
}

#[test]
fn results_widen_to_fit() {
    assert_eq!(ret("(fn:add int12:a int12:b (+ a b))"), "int13 [-4096..4094]");
    assert_eq!(ret("(fn:f int2:a int2:b (* a b))"), "int4 [-2..4]");
    assert_eq!(ret("(fn:f uint8:a (- a))"), "int9 [-255..0]");
    assert_eq!(ret("(fn:f int8:a (/ a -1))"), "int9 [-127..128]");
    fails("(fn:f int64:a (+ a 1))", "needs int65");
}

/// The central claim: an inferred range contains every real result and is not
/// wider than needed for a single operation.
#[test]
fn small_types_exhaustively() {
    for op in ["+", "-", "*", "/", "%"] {
        for (lo, hi) in [(-4, 3), (0, 7), (1, 5), (-6, -2)] {
            for (dlo, dhi) in [(-4, 3), (0, 7), (1, 5), (-6, -2)] {
                let body = format!("({op} a b)");
                let body = if "/%".contains(op) { format!("(if (= b 0) 0 {body})") } else { body };
                let mut v = vm(&format!("(fn:f int[{lo}..{hi}]:a int[{dlo}..{dhi}]:b {body})"));
                let Type::Int { lo: rlo, hi: rhi } = v.module().funcs[0].sig.ret else { panic!() };
                let mut seen = Vec::new();
                for a in lo..=hi {
                    for b in dlo..=dhi {
                        let want: i64 = match op {
                            "+" => a + b,
                            "-" => a - b,
                            "*" => a * b,
                            _ if b == 0 => 0,
                            "/" => a / b,
                            _ => a % b,
                        };
                        assert_eq!(v.call("f", &[a, b]), Ok(want), "({op} {a} {b})");
                        seen.push(want);
                    }
                }
                if op != "%" {
                    assert_eq!(seen.iter().min(), Some(&rlo), "{op} {lo}..{hi} {dlo}..{dhi}");
                    assert_eq!(seen.iter().max(), Some(&rhi), "{op} {lo}..{hi} {dlo}..{dhi}");
                }
            }
        }
    }
}

#[test]
fn divisor_must_be_proved_nonzero() {
    fails("(fn:f int8:a int8:b (/ a b))", "divisor is not 0");
    fails("(fn:f int8:a int8:b (if (> b -2) (/ a b) 0))", "divisor is not 0");
    compile("(fn:f int8:a int8:b (if (and (!= b 0) (> (/ a b) 1)) (% a b) 0))").unwrap();
    compile("(fn:f int8:a int8:b (if (or (= b 0) (> a 5)) 0 (/ a b)))").unwrap();
}

#[test]
fn facts_die_when_a_variable_changes() {
    fails("(fn:f (let (int8:x 5) (while (< x 9) (/ 1 x) (set x (check:int8 (- x 1))))))", "divisor");
    fails("(fn:f bool:c (let (int8:x 5) (if c (set x 0)) (/ 1 x)))", "divisor");
    fails("(fn:f (let (int8:x 5) (for i 0 3 (/ 1 x) (set x 0))))", "divisor");
    compile("(fn:f bool:c (let (int8:x 5) (if c (set x 7)) (/ 1 x)))").unwrap();
}

#[test]
fn conversions() {
    assert_eq!(run("(wrap:int8 200)"), -56);
    assert_eq!(run("(wrap:uint8 -1)"), 255);
    assert_eq!(run("(clamp:int[0..100] 250)"), 100);
    assert_eq!(run("(wrap:int64 (+ 9223372036854775807 1))"), i64::MIN);
    assert_eq!(run("(wrap:int8 (* 9223372036854775807 (+ 9223372036854775807 2)))"), -1);
    fails("(check:int4 100)", "always fails");
    fails("(wrap:int[0..100] 200)", "wrap needs");
    let mut v = vm("(fn:f int32:x (check:int4 x))");
    assert_eq!(v.call("f", &[7]), Ok(7));
    assert_eq!(v.call("f", &[8]), Err(Trap::OutOfRange { value: 8 }));
}

#[test]
fn control_flow() {
    assert_eq!(run("(let (int32:s 0) (for i 0 5 (set s (check:int32 (+ s i)))) s)"), 10);
    assert_eq!(run("(let (int32:s 7) (for i 5 5 (set s 0)) s)"), 7);
    assert_eq!(run("(let (int8:n 5) (while (> n 0) (set n (- n 1))) n)"), 0);
    assert_eq!(run("(let (int8:x 3  y (+ x 1)) (set x 9) (- x y))"), 5);
    assert_eq!(run("(let (bool:b true) (set b (not b)) (if b 1 2))"), 2);
    let src = "(fn:f bool:a bool:b bool:c (if (or (and a (not b)) (not (or a c))) 1 0))";
    let mut v = vm(src);
    for i in 0..8i64 {
        let (a, b, c) = (i & 1 != 0, i & 2 != 0, i & 4 != 0);
        let want = (a && !b) || !(a || c);
        assert_eq!(v.call("f", &[a as i64, b as i64, c as i64]), Ok(want as i64));
    }
}

#[test]
fn recursion() {
    let fib = "(fn:fib int[0..40]:n (if (< n 2) n (check:int32 (+ (fib (- n 1)) (fib (- n 2))))))";
    assert_eq!(vm(fib).call("fib", &[20]), Ok(6765));
    let len = "(fn:f int[0..90]:n (if (= n 0) 0 (check:int[0..100] (+ 1 (f (- n 1))))))";
    assert_eq!(vm(len).call("f", &[90]), Ok(90));
    assert_eq!(ret(len), "int8 [0..100]");
    fails("(fn:f int[0..9]:n (if (= n 0) 0 (+ 1 (f (- n 1)))))", "keeps growing");
}

#[test]
fn mistakes_are_reported() {
    fails("(fn:f int8:a (g a))", "unknown function g");
    fails("(fn:f int8:a (f 200))", "a is int8");
    fails("(let (x 1) (set x 2))", "constant");
    fails("(let (int8:x 1) (+ x (do (set x 2) x)))", "inside an operand");
    fails("(fn:f int:a a)", "needs a size");
    fails("(if 1 2 3)", "must be bool");
    fails("(+ 1", "never closed");
    fails(&"(".repeat(100_000), "nesting");
}

#[test]
fn limits_stop_hostile_code() {
    assert_eq!(vm("(while true 1)").call("main", &[]), Err(Trap::OutOfFuel));
    let mut v = vm("(fn:f int8:n (f n))");
    assert_eq!(v.call("f", &[1]), Err(Trap::StackOverflow));
    // A trap leaves the instance usable.
    assert_eq!(v.call("f", &[999]), Err(Trap::OutOfRange { value: 999 }));
}

#[test]
fn host_access_is_explicit_and_typed() {
    let src = "(extern int[0..100]:hp int8:id) (fn:f int8:i (+ (hp i) 1))";
    let m = compile(src).unwrap();
    let link = |h| Instance::new(m.clone(), h, Limits::default());
    assert!(matches!(link(Host::new()), Err(LinkError::NotGranted(_))));
    let wrong = Host::new().grant("int[0..100]:hp int[0..9]", |_| Ok(1)).unwrap();
    assert!(matches!(link(wrong), Err(LinkError::Signature { .. })));
    let host = || Host::new().grant("int[0..100]:hp int8:id", |a| Ok(a[0] * 10)).unwrap();
    let mut v = link(host()).unwrap();
    assert_eq!(v.call("f", &[3]), Ok(31));
    // The host itself broke its promise.
    assert_eq!(v.call("f", &[11]), Err(Trap::OutOfRange { value: 110 }));

    // Hand-made bytecode that passes a value the signature forbids.
    let evil = Module {
        hosts: m.hosts.clone(),
        funcs: vec![Func {
            sig: Sig { name: "f".into(), params: vec![], ret: Type::Nil, structs: vec![] },
            nregs: 1,
            guard: None,
            code: vec![Op::ldi(0, 5000), Op::new(Code::Host, 0, 0, 0), Op::new(Code::Ret, 0, 0, 0)],
        }],
        ..Module::default()
    };
    let mut v = Instance::new(evil, host(), Limits::default()).unwrap();
    assert_eq!(v.call("f", &[]), Err(Trap::OutOfRange { value: 5000 }));
}

/// Corrupts valid modules at random. Any outcome is fine except a panic or a hang.
#[test]
fn corrupted_bytecode_is_contained() {
    let sources = [
        include_str!("../../../examples/mod.tl"),
        include_str!("../../../examples/arrays.tl"),
        include_str!("../../../examples/contracts.tl"),
        include_str!("../../../bench/bench.tl"),
    ];
    let mut seed = 0x9E37_79B9_7F4A_7C15u64;
    let mut rnd = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed as usize
    };
    let mut ran = 0;
    for src in sources {
        let good = compile(src).unwrap();
        assert_eq!(Module::decode(&good.encode()).as_ref(), Ok(&good));
        let good = good.encode();
        for _ in 0..70_000 {
            let mut bytes = good.clone();
            for _ in 0..1 + rnd() % 4 {
                let i = rnd() % bytes.len();
                bytes[i] = if rnd() % 2 == 0 { rnd() as u8 } else { (rnd() % 8) as u8 };
            }
            if rnd() % 16 == 0 {
                bytes.truncate(rnd() % bytes.len());
            }
            let Ok(m) = Module::decode(&bytes) else { continue };
            let host = Host::new().grant("nil:print int64", |_| Ok(0)).unwrap();
            let limits = Limits { fuel: 5_000, stack: 512, depth: 32 };
            let Ok(mut v) = Instance::new(m, host, limits) else { continue };
            ran += 1;
            for f in v.module().funcs.clone() {
                let args: Vec<i64> = f.sig.params.iter().map(|t| match *t {
                    Type::Int { hi, .. } => hi,
                    _ => 1,
                }).collect();
                let _ = v.call(&f.sig.name, &args);
            }
        }
    }
    assert!(ran > 10_000, "only {ran} corrupted modules got as far as running");
}

#[test]
fn signatures_are_text() {
    for s in ["nil:print int64", "uint8:f", "int[-3..9]:g bool uint63 int1"] {
        assert_eq!(s.parse::<Sig>().unwrap().to_string(), s);
    }
    let named: Sig = " int12:add  int12:a int12:b ".parse().unwrap();
    assert_eq!(named.to_string(), "int12:add int12 int12");
    for bad in ["", "print", "nil:", "int:f", "int0:f", "int65:f", "uint64:f", "int[5..1]:f", "nil:f nil:x"] {
        assert!(bad.parse::<Sig>().is_err(), "{bad}");
    }
    assert!(Host::new().grant("nil:f", |_| Ok(0)).unwrap().grant("nil:f int8", |_| Ok(0)).is_err());
}

#[test]
fn fuel_is_reported() {
    let mut v = vm("(fn:f uint8:n (for i 0 n (g i))) (fn:g uint8:n n) (fn:spin (while true 1))");
    v.call("f", &[10]).unwrap();
    let ten = v.fuel_used();
    v.call("f", &[20]).unwrap();
    assert!(ten > 10 && v.fuel_used() > ten + 10);
    assert_eq!(v.call("spin", &[]), Err(Trap::OutOfFuel));
    assert_eq!(v.fuel_used(), Limits::default().fuel);
}
