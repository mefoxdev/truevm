use std::{cell::RefCell, rc::Rc};
use truelisp::compile;
use truevm::{ArrayRef, Code, Elem, Func, Host, Instance, LinkError, Limits, Module, Op, Sig, Trap, Type};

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
        Err(e) => assert!(e.to_string().contains(needle), "{src}\n{e}"),
    }
}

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

#[test]
fn example_file_works() {
    let out = Rc::new(RefCell::new(Vec::new()));
    let log = out.clone();
    let host = Host::new().grant("nil:print int64", move |a| {
        log.borrow_mut().push(a[0]);
        Ok(0)
    });
    let m = compile(include_str!("../../../examples/arrays.tl")).unwrap();
    let mut v = Instance::new(m, host.unwrap(), Limits::default()).unwrap();
    for seed in 0..=255 {
        out.borrow_mut().clear();
        let max = v.call("demo", &[seed]).unwrap();
        let mut s = seed;
        let mut want: Vec<i64> = (0..10).map(|_| {
            s = (s * 75 + 74) % 65521;
            s % 100 - 50
        }).collect();
        want.sort();
        assert_eq!((&*out.borrow(), max), (&want, want[9]));
    }
}

/// Every element size, at every position, compared with a plain Vec. The arrays
/// on both sides must not notice.
#[test]
fn elements_are_packed_without_touching_neighbours() {
    let types = [
        ("bool", 0, 1), ("uint1", 0, 1), ("int1", -1, 0), ("uint2", 0, 3), ("int3", -4, 3),
        ("uint4", 0, 15), ("int5", -16, 15), ("uint7", 0, 127), ("uint8", 0, 255), ("int8", -128, 127),
        ("int[-1..200]", -1, 200), ("uint16", 0, 65535), ("int17", -65536, 65535),
        ("uint32", 0, u32::MAX as i64), ("int32", i32::MIN as i64, i32::MAX as i64),
        ("uint33", 0, (1 << 33) - 1), ("uint63", 0, i64::MAX), ("int64", i64::MIN, i64::MAX),
    ];
    let mut r = Rng(88172645463325252);
    for (ty, lo, hi) in types {
        for n in [1usize, 3, 8, 64, 65, 130] {
            let show = |a: &str| {
                let x = format!("(at {a} i)");
                let x = if ty == "bool" { format!("(if {x} 1 0)") } else { x };
                format!("(for i 0 (len {a}) (out {x}))")
            };
            let src = format!(
                "(extern int[0..{}]:where) (extern {ty}:what) (extern nil:out int64:x)
                 (let ({ty}[{n}]:a (what) {ty}[{n}]:b (what) {ty}[{n}]:c (what))
                   (for i 0 100 (set (at b (where)) (what))) {} {} {})",
                n - 1, show("a"), show("b"), show("c")
            );
            let value = |r: &mut Rng| match r.n(4) {
                0 => lo,
                1 => hi,
                _ => (lo as i128 + (r.n(u64::MAX) as i128) % (hi as i128 - lo as i128 + 1)) as i64,
            };
            let first: Vec<i64> = (0..3).map(|_| value(&mut r)).collect();
            let writes: Vec<(i64, i64)> = (0..100).map(|_| (r.n(n as u64) as i64, value(&mut r))).collect();
            let mut want = vec![first[1]; n];
            writes.iter().for_each(|&(i, v)| want[i as usize] = v);
            let want = [vec![first[0]; n], want, vec![first[2]; n]].concat();

            let (places, mut values): (Vec<i64>, Vec<i64>) = writes.into_iter().unzip();
            values.splice(0..0, first);
            let (mut places, mut values) = (places.into_iter(), values.into_iter());
            let out = Rc::new(RefCell::new(Vec::new()));
            let log = out.clone();
            let host = Host::new()
                .grant(&format!("int[0..{}]:where", n - 1), move |_| Ok(places.next().unwrap())).unwrap()
                .grant(&format!("{ty}:what"), move |_| Ok(values.next().unwrap())).unwrap()
                .grant("nil:out int64", move |a| { log.borrow_mut().push(a[0]); Ok(0) }).unwrap();
            let m = compile(&src).unwrap_or_else(|e| panic!("{src}\n{e}"));
            Instance::new(m, host, Limits::default()).unwrap().call("main", &[]).unwrap();
            assert_eq!(*out.borrow(), want, "{ty}[{n}]");
        }
    }
}

#[test]
fn small_elements_take_little_memory() {
    let regs = |src: &str| compile(src).unwrap().funcs[0].nregs;
    let (bits, bytes) = (regs("(let (uint1[1536]:a 0) 1)"), regs("(let (uint8[1536]:a 0) 1)"));
    assert!(bits < 32 && (192..200).contains(&bytes), "{bits} {bytes}");
}

#[test]
fn an_index_must_be_proved() {
    let six = |i: &str| format!("(fn:f uint8:i int8:j uint8[6]:a (at a {i}))");
    for good in ["5", "(% i 6)", "(clamp:int[0..5] j)", "(check:int[0..5] j)", "(/ i 50)"] {
        ok(&six(good));
    }
    ok(&six("0").replace("(at a 0)", "(if (< i (len a)) (at a i) 0)"));
    ok(&six("0").replace("(at a 0)", "(if (and (>= j 0) (< j 6)) (at a j) 0)"));
    ok(&six("0").replace("(at a 0)", "(for k 0 (len a) (at a k))"));
    ok(&six("0").replace("(at a 0)", "(for k 0 5 (< (at a k) (at a (+ k 1))))"));
    for bad in ["i", "j", "(% j 6)", "(+ (% i 6) 1)", "(- (% i 6) 1)"] {
        fails(&six(bad), "cannot prove the index is inside a");
        fails(&format!("(fn:f uint8:i int8:j uint8[6]:a (set (at a {bad}) 1))"), "cannot prove the index");
    }
    for never in ["6", "-1", "(+ i 6)"] {
        fails(&six(never), "always outside a");
    }
    fails(&six("true"), "expected an integer");
    fails(&six("0").replace("(at a 0)", "(for k 0 6 (at a (+ k 1)))"), "cannot prove the index");

    // Any length: even the first element may be missing.
    fails("(fn:f uint8[]:a (at a 0))", "inside a: it can be int1 [0..0], but must be from 0 to (len a) - 1");
    ok("(fn:f uint8[]:a (if (> (len a) 0) (at a (- (len a) 1)) 0))");
    ok("(fn:f uint8[]:a uint8[]:b (if (= (len a) (len b)) (for i 0 (len a) (= (at a i) (at b i)))))");
    fails("(fn:f uint8[]:a uint8[]:b (for i 0 (len a) (at b i)))", "inside b");
    // Knowledge from a previous value of the variable must not help.
    fails("(fn:f uint8[9]:a (let (int8:i 0) (while true (at a i) (set i (clamp:int8 (+ i 1))))))", "inside a");
}

#[test]
fn contracts_can_speak_of_the_length() {
    let pick = "(fn:pick int16[]:xs uint8:i (requires (< i (len xs))) (at xs i))";
    ok(&format!("{pick} (let (int16[3]:a 7) (pick a 2))"));
    fails(&format!("{pick} (let (int16[3]:a 7) (pick a 3))"), "pick requires: this is false");
    fails(&format!("{pick} (fn:f int16[]:a (pick a 0))"), "pick requires: cannot prove");
    ok(&format!("{pick} (fn:f int16[]:a (if (> (len a) 0) (pick a 0) 0))"));
    ok("(fn:f uint8[]:a (ensures (= result (len a))) (let (uint24:n 0) (for i 0 (len a) (invariant (= n i)) (set n (+ n 1))) n))");
    fails("(fn:f uint8[4]:a (requires (> (at a 0) 1)) 1)", "a contract cannot look inside an array");
    fails("(fn:f uint8[4]:a (prove (> (at a 0) -1)))", "a contract cannot look inside an array");
    // The elements are known only by type, and each reading stands for itself.
    fails("(fn:f uint8[4]:a (if (!= (at a 0) 0) (/ 9 (at a 0)) 0))", "divisor");
    ok("(fn:f uint8[4]:a (let (x (at a 0)) (if (!= x 0) (/ 9 x) 0)))");
    fails("(fn:f int[1..9][4]:a (set (at a 0) 0))", "an element of a is int5 [1..9]");
    ok("(fn:f int[1..9][4]:a (/ 9 (at a 0)))");
}

#[test]
fn passing_an_array() {
    let fill = "(fn:fill int16[]:xs int16:v (for i 0 (len xs) (set (at xs i) v)))";
    let sum = "(fn:sum int64[]:xs (let (int64:s 0) (for i 0 (len xs) (set s (wrap:int64 (+ s (at xs i))))) s))";
    let src = format!("{fill} {sum} (let (int16[5]:a 1 int16[4]:b 2) (fill a 9) (+ (sum a) 0))");
    assert_eq!(vm(&src).call("main", &[]), Ok(45));
    // Reading through a wider type is fine, writing is not, however deep.
    let deep = format!("{fill} (fn:g int16[]:q (fill q 1)) (fn:h int16[]:p (g p))");
    fails(&format!("{deep} (let (int8[4]:a 0) (h a))"), "h changes p and can put any int16 there");
    fails(&format!("{sum} (let (bool[4]:a true) (sum a))"), "xs holds int64, but a holds bool");
    fails("(fn:f int8[]:a 1) (let (int16[4]:b 0) (f b))", "a holds int8, but b holds int16");
    let four = "(fn:f int8[4]:a (at a 3))";
    ok(&format!("{four} (let (int8[4]:b 0) (f b))"));
    ok(&format!("{four} (fn:g int8[]:b (if (= (len b) 4) (f b) 0))"));
    fails(&format!("{four} (let (int8[5]:b 0) (f b))"), "the length of a is 4, but the length of b is 5");
    fails(&format!("{four} (fn:g int8[]:b (f b))"), "the length of b is not known");
    fails(&format!("{four} (f 5)"), "a is int8[4], but this value is int4 [5..5]");
    // One array under two names: still nothing false can be concluded.
    let two = "(fn:f int8[2]:a int8[2]:b (let (x (at a 0)) (set (at b 0) 5) (prove (= x 5))))";
    fails(two, "cannot prove");
}

/// The order operands run in must not matter, so none of them may change an array.
#[test]
fn operands_cannot_change_an_array() {
    let bump = "(fn:bump int8[1]:p (set (at p 0) 1) 1) (fn:via int8[1]:p (bump p)) (fn:look int8[1]:p (at p 0))";
    let with = |body: &str| format!("{bump} (fn:f (let (int8[1]:a 0 int8:x 0) {body}))");
    for bad in ["(+ (at a 0) (bump a))", "(+ (at a 0) (via a))", "(if (= (via a) 1) 1 2)", "(at a (- (via a) 1))",
                "(set x (via a))", "(set (at a (- (via a) 1)) 2)", "(set (at a 0) (via a))", "(look a) (for i 0 (via a) 1)"] {
        fails(&with(bad), "a is set inside an operand");
    }
    ok(&with("(+ (at a 0) (look a))"));
    ok(&with("(let (n (via a)) (+ n (at a 0)))"));
    // The operand's own array is its own business, even under the same name.
    ok(&with("(+ x (let (int8[1]:a 3) (via a)))"));
    fails(&with("(+ x (let (int8[1]:b 3) (via a)))"), "a is set inside an operand");
}

#[test]
fn an_array_is_not_a_number() {
    let with = |body: &str| format!("(let (int8[2]:a 0 int8:x 0) {body})");
    for bad in ["(+ a 1)", "(wrap:int8 a)", "(at a a)", "(for i 0 a 1)", "(slice a 0 a)"] {
        fails(&with(bad), "expected an integer, found an array, int8[2]: take an element with (at a i)");
    }
    fails(&with("(set x a)"), "x is int8, but this value can be int8[2]");
    fails(&with("(let (int8:y a) 1)"), "y is int8, but this value can be int8[2]");
    fails(&with("(if a 1 2)"), "a condition must be bool, found int8[2]");
    fails(&with("(= a x)"), "= cannot compare int8[2] with int1 [0..0]");
    fails(&with("(< a a)"), "< cannot compare int8[2]");
    fails(&with("(if (= (at a 0) 0) a x)"), "branches have different types: int8[2] and int1 [0..0]");
    fails(&with("(set a 1)"), "set one element");
    fails(&with("(at x 0)"), "x is int1 [0..0], not an array");
    fails(&with("(set (at (do a) 0) 1)"), "expected the name of an array");
    fails(&with("(at b 0)"), "unknown name b");
    fails(&with("a[1]"), "an element is written (at a 1)");
    fails(&with("(at a)"), "expected (at array index)");
    fails(&with("(set (at a) 1)"), "expected (set (at array index) value)");
    fails(&with("(len)"), "expected (len array)");
    fails("(fn:at int8:x x)", "cannot be used as a name");
    fails("(let (int8[]:a 0) 1)", "how long is a?");
    fails("(let (int8[4000000]:a 0) 1)", "a is too big");
    fails("(let (int8[4]:a 200) 1)", "an element of a is int8");
    fails("(extern int8[4]:show)", "extern cannot return an array");
}

#[test]
fn array_types_are_text() {
    for t in ["uint8[4]", "bool[]", "int[0..100][20]", "int[-3..9][]", "int64[16777215]"] {
        assert_eq!(t.parse::<Type>().unwrap().to_string(), t);
    }
    for (bad, why) in [
        ("int[20]", "needs a size"), ("uint8[0]", "the length must be"), ("uint8[-1]", "the length must be"),
        ("uint8[n]", "the length must be"), ("uint8[+4]", "the length must be"), ("uint8[16777216]", "the length"),
        ("uint8[4][4]", "cannot hold arrays"), ("nil[4]", "cannot hold nil"), ("[4]", "unknown type"),
    ] {
        let e = bad.parse::<Type>().unwrap_err();
        assert!(e.contains(why), "{bad}: {e}");
    }
    assert!("nil:f uint8[4]".parse::<Sig>().is_ok() && "uint8[4]:f".parse::<Sig>().is_err());
    assert_eq!("str".parse::<Type>(), "uint8[]".parse::<Type>());
}

#[test]
fn arrays_obey_the_limits() {
    // Making an array costs fuel in proportion to its size.
    let mut v = vm("(fn:small (let (int64[10]:a 0) 1)) (fn:big (let (int64[10000]:a 0) 1))
                    (fn:spin (while true (let (int64[10000]:a 0) 1)))
                    (fn:deep int8:n (let (int64[1000]:a 0) (deep n)))
                    (fn:huge (let (int64[20000]:a 0) 1)) (fn:first uint8[1]:a (at a 0))");
    v.call("small", &[]).unwrap();
    let small = v.fuel_used();
    v.call("big", &[]).unwrap();
    assert!(v.fuel_used() - small == 9990, "{small} {}", v.fuel_used());
    assert_eq!(v.call("spin", &[]), Err(Trap::OutOfFuel));
    assert_eq!(v.call("deep", &[1]), Err(Trap::StackOverflow));
    assert_eq!(v.call("huge", &[]), Err(Trap::StackOverflow));
    // The host has no way to name an array, and a number must not pass for one.
    assert_eq!(v.call("first", &[0]), Err(Trap::WrongArg { position: 1, expected: "uint8[1]".into(), got: None }));
    assert_eq!(v.call("small", &[]), Ok(1));
}

/// An array is filled again each time, so nothing leaks from an earlier frame.
#[test]
fn a_new_array_is_clean() {
    let src = "(fn:dirty (let (int64[50]:a -1) 1))
               (fn:clean (let (uint1[3000]:a 0 int16:s 0) (for i 0 3000 (if (= (at a i) 1) (set s 1))) s))
               (fn:again (let (int16:s 0) (for k 0 9 (let (uint8[9]:a 0) (set s (+ (at a k) 0)) (set (at a k) 7))) s))";
    let mut v = vm(src);
    v.call("dirty", &[]).unwrap();
    assert_eq!((v.call("clean", &[]), v.call("again", &[])), (Ok(0), Ok(0)));
}

#[test]
fn hand_made_bytecode_stays_in_its_stack() {
    let bytes = ArrayRef::layout(Elem::Int { lo: 0, hi: 255 }, 16).0;
    let link = |consts: Vec<i64>, nregs, code: Vec<Op>| {
        let sig = Sig { name: "f".into(), params: vec![Type::Int { lo: i64::MIN, hi: i64::MAX }; 2], ret: Type::Nil, structs: vec![] };
        let m = Module { consts, funcs: vec![Func { sig, nregs, guard: None, code }], ..Module::default() };
        Instance::new(m, Host::new(), Limits { stack: 64, ..Limits::default() })
    };
    let ret = Op::new(Code::Ret, 0, 0, 0);
    let make = Op::new(Code::Array, 2, 3, 0);
    let two = ArrayRef::layout(Elem::Int { lo: 0, hi: 255 }, 2).0;
    let run = |code: Vec<Op>, a, b| link(vec![bytes, two], 5, code).unwrap().call("f", &[a, b]);

    // An honest array with a dishonest index.
    let load = vec![make, Op::new(Code::Load, 0, 2, 0), ret];
    let store = vec![make, Op::new(Code::Store, 2, 0, 1), ret];
    for i in [0, 15] {
        assert_eq!((run(load.clone(), i, 0), run(store.clone(), i, 7)), (Ok(0), Ok(0)));
    }
    for i in [16, -1, i64::MIN, i64::MAX] {
        assert_eq!(run(load.clone(), i, 0), Err(Trap::OutOfRange { value: i }));
        assert_eq!(run(store.clone(), i, 7), Err(Trap::OutOfRange { value: i }));
    }
    // A number that pretends to be an array.
    let mut r = Rng(0x9E37_79B9_7F4A_7C15);
    for n in 0..100_000u64 {
        let fake = r.n(u64::MAX) as i64 >> (n % 64);
        let fake = if n % 3 == 0 { fake & 0x3F_0FFF_FFFF } else { fake };
        let i = r.n(u64::MAX) as i64 >> (r.n(64));
        for op in [
            Op::new(Code::Load, 0, 0, 1), Op::new(Code::Store, 0, 1, 1), Op::new(Code::Fill, 0, 1, 0), Op::new(Code::Len, 0, 0, 0),
            Op::new(Code::Copy, 0, 1, 0), Op::new(Code::Same, 0, 0, 1), Op::new(Code::Slice, 0, 0, 1), Op::new(Code::Keep, 0, 1, 0),
            Op::new(Code::Release, 0, 0, 0), Op::new(Code::Join, 0, 0, 1), Op::new(Code::Digits, 0, 0, 0), Op::new(Code::Pack, 0, 0, 1),
        ] {
            let _ = run(vec![op, ret], fake, i);
        }
    }
    // Layouts and places the verifier must refuse.
    let rejected = |consts: Vec<i64>, nregs, op| matches!(link(consts, nregs, vec![op, ret]), Err(LinkError::Verify(_)));
    assert!(!rejected(vec![bytes], 5, make));
    assert!(rejected(vec![bytes], 4, make), "elements outside the frame");
    assert!(rejected(vec![], 5, make), "no such constant");
    for c in [0, -1, bytes & !0xFF_FFFF, bytes | 7 << 24, bytes | 1 << 32, bytes | 1 << 28] {
        assert!(rejected(vec![c], u16::MAX, make), "layout {c:x}");
    }
    // Signatures the VM does not support.
    let array = Type::Array { of: Elem::Bool, len: Some(2) };
    let sig = |params, ret| Sig { name: "g".into(), params, ret, structs: vec![] };
    let m = Module { hosts: vec![sig(vec![], array)], ..Module::default() };
    assert!(matches!(Instance::new(m, Host::new(), Limits::default()), Err(LinkError::Verify(_))));
    for op in [Op::new(Code::Pack, 0, 4, 1), Op::new(Code::Join, 0, 4, 1), Op::new(Code::Join, 0, 0, 2), Op::new(Code::Slice, 0, 0, 4), Op::new(Code::Keep, 0, 5, 0)] {
        assert!(rejected(vec![bytes, two], 5, op), "{op:?}");
    }
}

/// Random programs full of indexing. Whatever compiles must never trip the VM's
/// own check, which catches any index the compiler was wrong about.
#[test]
fn accepted_indexes_are_inside() {
    fn index(r: &mut Rng, vars: &[&str], depth: u32) -> String {
        if depth == 0 || r.n(3) == 0 {
            return match r.n(5) {
                0 => r.n(7).to_string(),
                1 => format!("(len {})", r.pick(&["p", "q"])),
                _ => r.pick(vars).into(),
            };
        }
        let (a, b) = (index(r, vars, depth - 1), index(r, vars, depth - 1));
        match r.n(7) {
            0..=1 => format!("(+ {a} {b})"),
            2..=3 => format!("(- {a} {b})"),
            4 => format!("(% {a} {})", r.pick(&["3", "5"])),
            5 => format!("(at {} {b})", r.pick(&["p", "q"])),
            _ => format!("(/ {a} 2)"),
        }
    }
    fn cond(r: &mut Rng, vars: &[&str]) -> String {
        let (a, b) = (index(r, vars, 1), index(r, vars, 1));
        let one = format!("({} {a} {b})", r.pick(&["<", "<=", ">", ">=", "=", "!="]));
        match r.n(4) {
            0 => format!("(and {one} {})", cond(r, vars)),
            1 => format!("(or {one} {})", cond(r, vars)),
            _ => one,
        }
    }
    fn stmt(r: &mut Rng, vars: &[&str], depth: u32) -> String {
        match r.n(if depth == 0 { 3 } else { 6 }) {
            0 => format!("(set x (clamp:int[-2..9] {}))", index(r, vars, 2)),
            1..=2 => format!("(set (at {} {}) (clamp:int4 {}))", r.pick(&["p", "q"]), index(r, vars, 1), index(r, vars, 1)),
            3 => format!("(if {} {} {})", cond(r, vars), stmt(r, vars, depth - 1), stmt(r, vars, depth - 1)),
            4 => {
                let inner = [vars, &["i"]].concat();
                format!("(for i {} {} {})", r.pick(&["0", "1", "x"]), index(r, vars, 1), stmt(r, &inner, depth - 1))
            }
            _ => format!("(g {} {})", r.pick(&["p", "q"]), index(r, vars, 1)),
        }
    }
    let run = |seed: u64| {
        let mut r = Rng(seed);
        let (mut accepted, mut tried) = (0u32, 0u32);
        while accepted < 400 {
            tried += 1;
            let body: String = (0..1 + r.n(2)).map(|_| stmt(&mut r, &["a", "x"], 2)).collect();
            let g = "(fn:g int4[]:p int[-9..90]:k (if (and (>= k 0) (< k (len p))) (set (at p k) -1)))";
            let src = format!(
                "{g} (fn:f int4[]:p int4[5]:q int[-2..9]:a (let (int[-2..9]:x 0) {body} x))
                 (fn:run int[-2..9]:a (let (int4[1]:one 1 int4[3]:three 2 int4[5]:q 3)
                   (f one q a) (f three q a) (f q q a) 0))"
            );
            let Ok(m) = compile(&src) else { continue };
            // Most programs do not index at all or only by constants; skip them.
            if m.funcs[1].code.iter().filter(|o| matches!(o.code, Code::Load | Code::Store)).count() == 0 {
                continue;
            }
            accepted += 1;
            let mut v = Instance::new(m, Host::new(), Limits::default()).unwrap();
            for a in -2..=9 {
                assert_eq!(v.call("run", &[a]), Ok(0), "a={a}\n{src}");
            }
        }
        tried
    };
    let tried: u32 = std::thread::scope(|s| {
        let jobs: Vec<_> = (1..=6).map(|n| s.spawn(move || run(0x9E37_79B9_7F4A_7C15u64.wrapping_mul(n)))).collect();
        jobs.into_iter().map(|j| j.join().unwrap()).sum()
    });
    println!("2400 programs accepted of {tried}");
}
