//! Arrays lent by the host: what crosses the boundary and what never does.
use std::panic::{catch_unwind, AssertUnwindSafe};
use truelisp::compile;
use truevm::{Arg, ArrayRef, Code, Elem, Element, Func, Host, HostArray, Instance, Limits, Module, Op, Sig, Trap, Type};

fn module(src: &str) -> Module {
    compile(src).unwrap_or_else(|e| panic!("{src}\n{e}"))
}
fn vm(src: &str) -> Instance {
    Instance::new(module(src), Host::new(), Limits::default()).unwrap()
}

const REVERSE: &str = "(for i 0 (/ (len xs) 2)
    (let (j (- (len xs) 1 i) x (at xs i))
      (set (at xs i) (at xs j))
      (set (at xs j) x)))";

/// Every type of the host, with every type of the script that holds its values.
#[test]
fn elements_survive_the_trip() {
    fn check<T: Element + PartialEq + std::fmt::Debug>(types: &[&str]) {
        let (lo, hi) = T::RANGE;
        for ty in types {
            let mut v = vm(&format!("(fn:f {ty}[]:xs {REVERSE})"));
            for n in [0usize, 1, 2, 63, 64, 65, 200] {
                let mut xs: Vec<T> = (0..n as i64)
                    .map(|i| T::new(match i % 4 { 0 => lo, 1 => hi, 2 => 0, _ => i.clamp(lo, hi) }))
                    .collect();
                let want: Vec<T> = xs.iter().rev().copied().collect();
                assert_eq!(v.call_with("f", [(&mut xs).into()]), Ok(0));
                assert_eq!(xs, want, "{ty}[{n}]");
            }
        }
    }
    check::<bool>(&["bool", "uint1", "int8", "int64"]);
    check::<i8>(&["int8", "int9", "int64"]);
    check::<u8>(&["uint8", "int9", "uint63", "int[0..255]"]);
    check::<i16>(&["int16", "int40"]);
    check::<u16>(&["uint16", "int17"]);
    check::<i32>(&["int32", "int64"]);
    check::<u32>(&["uint32", "int33"]);
    check::<i64>(&["int64"]);
}

#[test]
fn a_bad_element_stops_the_call_before_it_starts() {
    let mut v = vm("(fn:f int[0..100][]:xs (for i 0 (len xs) (set (at xs i) 0)))");
    for at in [0, 63, 64, 99] {
        for bad in [101u8, 255] {
            let mut xs = [50u8; 100];
            xs[at] = bad;
            let before = xs;
            assert_eq!(v.call_with("f", [(&mut xs).into()]), Err(Trap::OutOfRange { value: bad as i64 }));
            assert_eq!((v.fuel_used(), xs), (0, before));
        }
    }
    let mut v = vm("(fn:f bool[2]:xs 1)");
    assert_eq!(v.call_with("f", [(&mut [1i64, 2]).into()]), Err(Trap::OutOfRange { value: 2 }));
}

/// Stops the script at every possible moment: the host sees all of the changes or
/// none.
#[test]
fn changes_arrive_together_or_not_at_all() {
    let src = "(fn:f uint8[]:a int16[3]:b (for i 0 (len a) (set (at a i) 1)) (for i 0 3 (set (at b i) -1)) 7)";
    let (mut stopped, mut finished) = (0, 0);
    for fuel in 0..400 {
        let mut v = Instance::new(module(src), Host::new(), Limits { fuel, ..Limits::default() }).unwrap();
        let (mut a, mut b) = ([0u8; 20], vec![5i32; 3]);
        match v.call_with("f", [(&mut a).into(), (&mut b).into()]) {
            Ok(7) => {
                assert_eq!((a, &b[..]), ([1; 20], &[-1; 3][..]));
                finished += 1;
            }
            Err(Trap::OutOfFuel) => {
                assert_eq!((a, &b[..]), ([0; 20], &[5; 3][..]));
                stopped += 1;
            }
            other => panic!("{other:?}"),
        }
    }
    assert!(stopped > 50 && finished > 50, "{stopped} {finished}");

    // Any other reason to stop is no different.
    let src = "(extern int8:ask) (fn:f int8[2]:a int8:how (requires (< how 9) (= (len a) 2))
        (set (at a 0) 1)
        (if (= how 0) (set (at a 1) (check:int[0..5] (ask))))
        (if (= how 1) (ask))
        (if (= how 2) (f a 3))
        (if (= how 3) (while true 1)))";
    let host = Host::new().grant("int8:ask", |_| Ok(77)).unwrap();
    let mut v = Instance::new(module(src), host, Limits { fuel: 1000, ..Limits::default() }).unwrap();
    for (how, want) in [
        (0, Err(Trap::OutOfRange { value: 77 })), (1, Ok(0)), (2, Err(Trap::OutOfFuel)),
        (3, Err(Trap::OutOfFuel)), (9, Err(Trap::Requires("f".into()))),
    ] {
        let mut a = [3i8, 4];
        let got = v.call_with("f", [(&mut a).into(), how.into()]);
        assert_eq!(a, if want.is_ok() { [1, 4] } else { [3, 4] }, "{how}");
        assert_eq!(got, want);
    }
}

#[test]
fn a_value_must_fit_the_host_too() {
    let mut v = vm("(fn:f int64[]:a int64[]:b int64:x (set-first a 1) (set-first b x))
                    (fn:set-first int64[]:a int64:x (if (> (len a) 0) (set (at a 0) x)))");
    let (mut a, mut b) = ([0u8; 2], [0u8; 2]);
    // The first array is fine, the second is not: neither changes.
    for x in [256, -1, i64::MAX] {
        let got = v.call_with("f", [(&mut a).into(), (&mut b).into(), x.into()]);
        assert_eq!((got, a, b), (Err(Trap::OutOfRange { value: x }), [0; 2], [0; 2]));
    }
    assert_eq!(v.call_with("f", [(&mut a).into(), (&mut b).into(), 255.into()]), Ok(0));
    assert_eq!((a, b), ([1, 0], [255, 0]));
}

/// The promise in a signature is kept even by bytecode that ignores it.
#[test]
fn bytecode_cannot_hand_out_a_wrong_element() {
    let mut m = module("(fn:f int[0..127][2]:a int8:x int8:y (set (at a 1) (clamp:int[0..127] x)) y)");
    m.funcs[0].sig.params[0] = Type::Array { of: Elem::Int { lo: 0, hi: 100 }, len: Some(2) };
    m.funcs[0].sig.ret = Type::Int { lo: 0, hi: 1 };
    let mut v = Instance::new(m, Host::new(), Limits::default()).unwrap();
    for (x, y, want) in [(100, 1, Ok(1)), (101, 1, Err(Trap::OutOfRange { value: 101 })), (5, 2, Err(Trap::OutOfRange { value: 2 }))] {
        let mut a = [7u8, 8];
        let got = v.call_with("f", [(&mut a).into(), x.into(), y.into()]);
        assert_eq!(a, if want.is_ok() { [7, 100] } else { [7, 8] });
        assert_eq!(got, want);
    }
}

#[test]
fn arguments_must_have_the_right_shape() {
    let mut v = vm("(fn:f uint8[4]:a int8:n 1) (fn:g uint8[]:a (requires (> (len a) 1)) (at a 1))");
    let mut say = |name: &str, args: Vec<Arg>| v.call_with(name, args).map_err(|t| t.to_string());
    let (mut three, mut four) = ([1u8; 3], [9u8; 4]);
    assert_eq!(say("f", vec![(&mut four).into(), 1.into()]), Ok(1));
    for (args, want) in [
        (vec![(&mut three).into(), 1.into()], "argument 1 must be uint8[4], but it is an array of 3"),
        (vec![1.into(), 1.into()], "argument 1 must be uint8[4], but it is a number"),
        (vec![(&mut four).into(), (&mut [0u8; 1]).into()], "argument 2 must be int8, but it is an array of 1"),
        (vec![1.into()], "expected 2 arguments, got 1"),
    ] {
        assert_eq!(say("f", args), Err(want.into()));
    }
    // `requires` can speak of the length, and the VM checks it for the host.
    assert_eq!(say("g", vec![(&mut four).into()]), Ok(9));
    for n in [0, 1] {
        assert_eq!(say("g", vec![(&mut four[..n]).into()]), Err("arguments break the requires of g".into()));
    }
}

#[test]
fn arrays_share_the_stack_limit() {
    let src = "(fn:f uint8[]:a uint8[]:b (len a)) (fn:deep uint8[]:a int8:n (deep a n))";
    let limits = Limits { stack: 100, ..Limits::default() };
    let mut v = Instance::new(module(src), Host::new(), limits).unwrap();
    let (mut big, mut small) = (vec![1u8; 800], vec![1u8; 700]);
    for _ in 0..50 {
        // Room is given back after every call, whatever its outcome.
        assert_eq!(v.call_with("f", [(&mut big).into(), (&mut []as &mut [u8]).into()]), Err(Trap::StackOverflow));
        assert_eq!(v.call_with("f", [(&mut small).into(), (&mut [1u8; 200]).into()]), Err(Trap::StackOverflow));
        assert_eq!(v.call_with("deep", [(&mut small).into(), 1.into()]), Err(Trap::StackOverflow));
        assert_eq!(v.call_with("f", [(&mut small).into(), (&mut [1u8; 9]).into()]), Ok(700));
    }
}

/// Bytecode that forges references to look for what earlier calls left behind.
#[test]
fn nothing_survives_a_call() {
    const STACK: usize = 400;
    let any = Type::Int { lo: i64::MIN, hi: i64::MAX };
    let func = |name: &str, params, nregs, code| Func { sig: Sig { name: name.into(), params, ret: any, structs: vec![] }, nregs, guard: None, code };
    let op = |code, a, b, c| Op::new(code, a, b, c);
    let array = Type::Array { of: Elem::Int { lo: i64::MIN, hi: i64::MAX }, len: None };
    let m = Module {
        hosts: vec!["int64:ask".parse().unwrap()],
        funcs: vec![
            // Reads slot x through a forged reference.
            func("peek", vec![any], 2, vec![Op::ldi(1, 0), op(Code::Load, 0, 0, 1), op(Code::Ret, 0, 0, 0)]),
            // Reads a register it never wrote.
            func("stale", vec![], 300, vec![op(Code::Ret, 299, 0, 0)]),
            // Hides the first element of an array in slot x.
            func("hide", vec![array, any], 4, vec![
                Op::ldi(2, 0), op(Code::Load, 3, 0, 2), op(Code::Store, 1, 2, 3), op(Code::Ret, 3, 0, 0),
            ]),
            func("fill", vec![any, any], 2, vec![op(Code::Fill, 0, 1, 0), op(Code::Ret, 1, 0, 0)]),
            // Leaves the first element deep in the frame of a callee.
            func("outer", vec![array], 2, vec![op(Code::Mov, 1, 0, 0), op(Code::Call, 5, 1, 0), Op::ldi(0, 0), op(Code::Ret, 0, 0, 0)]),
            func("inner", vec![array], 50, vec![Op::ldi(1, 0), op(Code::Load, 49, 0, 1), op(Code::Ret, 49, 0, 0)]),
            // Leaves copies in the arena, and one more in the place it is kept at.
            func("grow", vec![array], 4, vec![
                op(Code::Mark, 1, 0, 0), op(Code::Join, 2, 0, 0), op(Code::Join, 2, 2, 0), op(Code::Keep, 2, 1, 0),
                op(Code::Ret, 1, 0, 0),
            ]),
            func("wait", vec![array], 2, vec![op(Code::Host, 0, 1, 0), op(Code::Ret, 1, 0, 0)]),
        ],
        consts: vec![ArrayRef::layout(Elem::Int { lo: i64::MIN, hi: i64::MAX }, 1).0],
        ..Module::default()
    };
    let host = Host::new().grant("int64:ask", |_| panic!("on purpose")).unwrap();
    let mut v = Instance::new(m, host, Limits { stack: STACK, ..Limits::default() }).unwrap();
    let slot = |i: usize, len: i64| ArrayRef::layout(Elem::Int { lo: i64::MIN, hi: i64::MAX }, len as u32).at(i).0;
    let clean = |v: &mut Instance, when: &str| {
        // `peek` itself uses the first two slots.
        for i in 2..STACK {
            assert_eq!(v.call("peek", &[slot(i, 1)]), Ok(0), "slot {i} after {when}");
        }
        assert_eq!(v.call("stale", &[]), Ok(0), "after {when}");
    };
    clean(&mut v, "nothing");
    let mut secret = [1234i64; 40];
    for i in 0..STACK {
        let _ = v.call_with("hide", [(&mut secret).into(), slot(i, 1).into()]);
        if i % 40 == 0 {
            clean(&mut v, &format!("hiding in {i}"));
        }
    }
    assert_eq!(v.call_with("outer", [(&mut secret).into()]), Ok(0));
    clean(&mut v, "a callee");
    assert_eq!(v.call_with("grow", [(&mut secret).into()]), Ok(STACK as i64));
    clean(&mut v, "the arena");
    for (i, len) in [(0, STACK as i64), (0, 2), (300, 50), (399, 1)] {
        let _ = v.call("fill", &[slot(i, len), 1234]);
        clean(&mut v, &format!("filling {len} from {i}"));
    }
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| ()));
    let r = catch_unwind(AssertUnwindSafe(|| v.call_with("wait", [(&mut secret).into()])));
    std::panic::set_hook(hook);
    assert!(r.is_err());
    clean(&mut v, "a panic in the host");
}

/// The host may keep elements any way it likes, and one that the script only
/// reads is never written to.
#[test]
fn a_host_can_bring_its_own_array() {
    struct Column<'a> { cells: &'a mut [[u16; 3]], constant: bool }
    impl HostArray for Column<'_> {
        fn length(&self) -> usize { self.cells.len() }
        fn range(&self) -> (i64, i64) { (0, 65535) }
        fn read(&self, first: usize, out: &mut [i64]) {
            for (i, o) in out.iter_mut().enumerate() { *o = self.cells[first + i][1] as i64 }
        }
        fn write(&mut self, first: usize, values: &[i64]) {
            assert!(!self.constant, "written to, though nothing changed");
            for (i, &v) in values.iter().enumerate() { self.cells[first + i][1] = v as u16 }
        }
    }
    let mut v = vm("(fn:sum uint16[]:a (let (uint40:s 0) (for i 0 (len a) (set (at a i) (at a i)) (set s (clamp:uint40 (+ s (at a i))))) s))
                    (fn:double uint16[]:a (for i 0 (len a) (set (at a i) (wrap:uint16 (* 2 (at a i))))))");
    let mut cells = [[1, 2, 3]; 100];
    let mut sum = |constant| v.call_with("sum", [Arg::Array(Box::new(Column { cells: &mut cells, constant }))]);
    assert_eq!(sum(true), Ok(200));
    v.call_with("double", [Arg::Array(Box::new(Column { cells: &mut cells, constant: false }))]).unwrap();
    assert_eq!(cells, [[1, 4, 3]; 100]);
}
