//! Strings, slices, `type:`, arrays as results and arrays for host functions.
use std::cell::RefCell;
use std::rc::Rc;
use truelisp::compile;
use truevm::{Arg, ArrayRef, Code, Elem, Func, Host, Instance, Limits, Module, Op, Sig, Trap, Type, Value};

type Log = Rc<RefCell<Vec<String>>>;

fn show(log: &Log) -> Host {
    let log = log.clone();
    Host::new()
        .grant_with("nil:show str:text", move |a| {
            let [Value::Array(text)] = a else { panic!("not one array") };
            log.borrow_mut().push(text.text());
            Ok(0)
        })
        .unwrap()
}
fn vm(src: &str) -> Instance {
    let module = compile(src).unwrap_or_else(|e| panic!("{src}\n{e}"));
    let host = if module.hosts.is_empty() { Host::new() } else { show(&Log::default()) };
    Instance::new(module, host, Limits::default()).unwrap()
}
/// The text that an expression gives.
fn text(src: &str) -> String {
    let mut v = vm(src);
    let n = v.call("main", &[]).unwrap_or_else(|t| panic!("{src}\n{t}"));
    assert_eq!(n as usize, v.result().len());
    v.result().text()
}
fn number(src: &str) -> i64 {
    vm(src).call("main", &[]).unwrap_or_else(|t| panic!("{src}\n{t}"))
}
fn ok(src: &str) {
    vm(src);
}
fn fails(src: &str, why: &str) {
    match compile(src) {
        Ok(_) => panic!("compiled: {src}"),
        Err(e) => assert!(e.to_string().contains(why), "{src}\n{e}\nwanted: {why}"),
    }
}

#[test]
fn string_literals() {
    assert_eq!(text(r#""Привет""#), "Привет");
    assert_eq!(text(r#""""#), "");
    assert_eq!(text(r#""( ; ) \"a\\b\" \n\t.""#), "( ; ) \"a\\b\" \n\t.");
    assert_eq!(number(r#"(len "Привет")"#), 12);
    assert_eq!(number(r#"(at "=" 0)"#), 61);
    for (bad, at, why) in [
        ("\"abc", "1:1", "never closed"), ("\"ab\nc\"", "1:1", "never closed"), ("(len \"a\\q\")", "1:8", "after \\ in a string"),
        ("(len \"a\"x)", "1:9", "a space after the string"), ("(len \"а\") )", "1:11", "unexpected )"), ("\"a\\", "1:3", "after \\"),
    ] {
        let e = compile(bad).unwrap_err().to_string();
        assert!(e.starts_with(at) && e.contains(why), "{bad}: {e}");
    }
    fails(r#"(at "abc" 3)"#, "the index is always outside \"abc\"");
}

#[test]
fn making_values() {
    assert_eq!(number("(type:int8 5)"), 5);
    assert_eq!(number("(fn:f uint8:x (if (< x 9) (type:int[0..8] x) 0)) (f 7)"), 7);
    fails("(fn:f uint8:x (type:int8 x))", "this is int8, but this value can be uint8");
    fails("(type:int8 1 2)", "needs one operand");
    fails("(type:nil 1)", "no values of type nil");
    fails("(type:array 1 2)", "an array of what?");
    fails("(type:colour 1)", "unknown type colour");

    let sum = "(fn:sum int64[]:xs (let (int64:s 0) (for i 0 (len xs) (set s (wrap:int64 (+ s (at xs i))))) s))";
    assert_eq!(number(&format!("{sum} (sum (type:uint8[] 2 3 5 7))")), 17);
    assert_eq!(number(&format!("{sum} (fn:f int8:x (sum (type:int16[3] x (* x x) -1))) (f 9)")), 89);
    assert_eq!(number(&format!("{sum} (sum (type:int64[]))")), 0);
    assert_eq!(number("(let (a (type:bool[] true false true)) (if (at a 1) 1 (if (at a 2) 2 3)))"), 2);
    let many: String = (0..5000).map(|i| format!(" {}", i % 251)).collect();
    assert_eq!(number(&format!("{sum} (sum (type:uint8[]{many}))")), (0..5000).map(|i| i % 251).sum::<i64>());
    fails("(type:uint8[] 1 256)", "an element is uint8, but this value can be int10 [256..256]");
    fails("(fn:f int8:x (type:uint8[] x))", "an element is uint8, but this value can be int8");
    fails("(type:uint8[2] 1 2 3)", "uint8[2] has 2 elements, but 3 are given");
    fails("(type:uint8[] \"abc\")", "an element is uint8, but this value can be uint8[3]");

    assert_eq!(text(r#"(fn:f int64:x (type:str "<" x "|" -5 "|" "" 0 ">")) (f -9223372036854775808)"#), "<-9223372036854775808|-5|0>");
    assert_eq!(text("(type:str)"), "");
    fails("(type:str true)", "a bool has no text; choose one: (if true \"yes\" \"no\")");
    fails("(type:str (type:int16[] 300 1))", "text is made of other texts and numbers, but this is int16[2]");
}

/// Lengths are known to the prover, also after joining.
#[test]
fn lengths_are_proved() {
    ok(r#"(fn:f uint16:x (let (s (type:str "ab" x)) (prove (>= (len s) 3) (<= (len s) 7)) (at s 2)))"#.replace(") (<=", ")) (prove (<=").as_str());
    fails(r#"(fn:f uint16:x (at (type:str "ab" x) 3))"#, "cannot prove the index is inside");
    ok("(fn:f str:s (if (> (len s) 5) (at (slice s 2 (len s)) 3) 0))");
    ok("(fn:f str:s (if (= s \"abc\") (at s 2) 0))");
    fails("(fn:f str:s (if (!= s \"abc\") (at s 2) 0))", "cannot prove the index is inside s");
    ok("(fn:f str:s (requires (> (len s) 0)) (ensures (= (len result) (- (len s) 1))) (slice s 1 (len s)))
        (fn:g str:s (if (> (len s) 2) (at (f s) 1) 0))");
    fails("(fn:f str:s (requires (= s \"a\")) 1)", "a contract cannot look inside an array");
    fails("(fn:f str:s (requires (= (at \"a\" 0) 1)) 1)", "a contract cannot look inside an array");
}

#[test]
fn slices() {
    let s = |body: &str| text(&format!("(fn:f str:s uint8:n {body}) (f \"hello world\" 4)"));
    assert_eq!(s("(slice s 0 (len s))"), "hello world");
    assert_eq!(s("(if (<= n (len s)) (slice s n (len s)) s)"), "o world");
    assert_eq!(s("(if (<= 8 (len s)) (slice (slice s 1 8) 2 5) s)"), "lo ");
    assert_eq!(s("(slice s 0 0)"), "");
    fails("(fn:f str:s (slice s 0 3))", "cannot prove the slice ends inside s: the end can be int3 [3..3], but must be at most (len s)");
    fails("(fn:f str:s int8:n (if (<= n (len s)) (slice s n (len s)) s))", "cannot prove the slice starts inside s");
    fails("(slice \"abcdef\" 4 2)", "cannot prove the slice does not end before it starts");
    fails("(slice \"abc\" 0 4)", "must be at most 3");
    fails("(slice \"abc\" 0)", "expected (slice array from to)");
    fails("(slice 5 0 0)", "5 is int4 [5..5], not an array");
    // Every element size, at every offset.
    for ty in ["bool", "uint1", "uint2", "int4", "uint8", "int13", "uint32", "int64"] {
        let one = if ty == "bool" { "(= (% i 3) 0)" } else { "(% i 2)" };
        let src = format!("
            (fn:count {ty}[]:a {ty}[]:b (requires (= (len a) (len b)))
              (let (uint24:n 0) (for i 0 (len a) (invariant (<= n i)) (if (= (at a i) (at b i)) (set n (+ n 1)))) n))
            (fn:f int[0..70]:from int[0..70]:to (requires (<= from to))
              (let ({ty}[70]:a {} {ty}[70]:b {})
                (for i 0 70 (set (at a i) {one}))
                (if (= (slice a from to) (slice a from to))
                  (let (c (slice a from to)) (for i 0 70 (set (at b i) (at a i)))
                    (for i 0 70 (set (at a i) (at a 0)))
                    (+ (count c (slice b from to)) 0)) -1)))",
            if ty == "bool" { "false" } else { "0" }, if ty == "bool" { "false" } else { "0" });
        let mut v = vm(&src);
        for (from, to) in [(0, 0), (0, 70), (1, 70), (7, 9), (31, 65), (63, 64), (64, 70), (5, 6), (70, 70)] {
            assert_eq!(v.call("f", &[from, to]), Ok(to - from), "{ty} {from} {to}");
        }
    }
}

#[test]
fn a_function_can_change_a_slice() {
    let src = "(fn:fill str:xs uint8:v (for i 0 (len xs) (set (at xs i) v)))";
    assert_eq!(text(&format!("{src} (let (uint8[6]:a \"abcdef\") (fill (slice a 2 4) 95) a)")), "ab__ef");
    let e = "fill changes xs, but a is constant; declare it with a type in let";
    fails(&format!("{src} (let (a \"abc\") (fill a 1))"), e);
    fails(&format!("{src} (let (a \"abc\") (fill (slice a 0 1) 1))"), e);
    fails(&format!("{src} (fill \"abc\" 1)"), "fill changes xs, so it needs an array that has a name");
    fails(&format!("{src} (fn:g str:a (+ 1 (do (fill (slice a 0 0) 1) 1)))"), "a is set inside an operand");
    fails("(let (a \"abc\") (set (at a 0) 1))", "a is constant");
}

#[test]
fn comparing() {
    for (a, b, same) in [("abc", "abc", 1), ("abc", "abd", 0), ("abc", "ab", 0), ("", "", 1), ("", "a", 0)] {
        for (op, want) in [("=", same), ("!=", 1 - same)] {
            let f = format!("(fn:f str:a str:b ({op} a b))");
            assert_eq!(number(&format!("{f} (f \"{a}\" \"{b}\")")), want);
            assert_eq!(number(&format!("{f} (if (f \"{a}\" \"{b}\") 1 0)")), want);
            assert_eq!(number(&format!("(fn:f str:a str:b (if ({op} a b) 1 0)) (f \"{a}\" \"{b}\")")), want);
            assert_eq!(number(&format!("(fn:f str:a str:b (if (not ({op} a b)) 0 1)) (f \"{a}\" \"{b}\")")), want);
        }
    }
    // Elements are compared as numbers, however they are stored.
    assert_eq!(number("(= (type:int16[] 1 2 200) (type:uint8[] 1 2 200))"), 1);
    assert_eq!(number("(= (type:int8[] -1) (type:uint8[] 255))"), 0);
    fails("(= (type:bool[] true) (type:uint1[] 1))", "= cannot compare bool[1] with uint1[1]");
    fails("(< \"a\" \"b\")", "< cannot compare uint8[1]");
}

#[test]
fn functions_return_arrays() {
    let name = r#"(fn:name uint8:item (if (= item 0) "Меч" (if (= item 1) "Щит" (type:str "№" item))))"#;
    for (i, want) in [(0, "Меч"), (1, "Щит"), (77, "№77")] {
        let mut v = vm(name);
        assert_eq!(v.call("name", &[i]), Ok(want.len() as i64));
        assert_eq!(v.result().text(), want);
    }
    assert_eq!(text(&format!("{name} (type:str (name 1) \", \" (name 7) \", \" (name 0))")), "Щит, №7, Меч");
    assert_eq!(text("(fn:stars uint8:n (if (= n 0) \"\" (type:str (stars (- n 1)) \"*\"))) (stars 5)"), "*****");
    // Local arrays are gone when the function returns, their copy is not.
    let local = "(fn:f uint8:x (let (uint8[3]:a x) (set (at a 1) 45) a)) (fn:dirt (let (uint8[90]:z 122) (at z 1)))";
    assert_eq!(text(&format!("{local} (let (a (f 65) b (f 66)) (dirt) (type:str a b (f 67)))")), "A-AB-BC-C");
    assert_eq!(text("(type:str (let (uint8[2]:a 65) a) (let (uint8[2]:b 66) b))"), "AABB");
    // The type of the result covers every branch.
    let mut v = vm("(fn:f bool:b (if b (type:int8[] -1 2) (type:uint16[] 7 8)))");
    assert_eq!(v.module().funcs[0].sig.ret.to_string(), "int[-128..65535][2]");
    v.call("f", &[1]).unwrap();
    assert_eq!(v.result().to_vec::<i32>(), Some(vec![-1, 2]));
    v.call("f", &[0]).unwrap();
    assert_eq!((v.result().to_vec::<u8>(), v.result().range()), (Some(vec![7, 8]), (-128, 65535)));
    // Changes and a result, or neither.
    let mut v = vm("(fn:f str:a uint8:x (for i 0 (len a) (set (at a i) x)) (if (> x 9) (slice a 0 (check:int[0..5] (len a))) \"small\"))");
    let mut a = *b"abcd";
    assert_eq!((v.call_with("f", [(&mut a).into(), 65.into()]), v.result().text()), (Ok(4), "AAAA".into()));
    let mut long = *b"abcdef";
    assert_eq!(v.call_with("f", [(&mut long).into(), 65.into()]), Err(Trap::OutOfRange { value: 6 }));
    assert_eq!((v.result().is_empty(), a, long), (true, *b"AAAA", *b"abcdef"));
    // A value that does not fit the host's array stops the call as a whole.
    let mut v = vm("(fn:f int16[]:a (for i 0 (len a) (set (at a i) 300)) \"done\")");
    assert_eq!(v.call_with("f", [(&mut [1u8]).into()]), Err(Trap::OutOfRange { value: 300 }));
    assert!(v.result().is_empty());
}

/// The part that a function returns can lie anywhere over the place it goes to.
#[test]
fn any_slice_of_a_local_text_can_be_returned() {
    // Three whole slots, so its end lies exactly where the copy has to end.
    let mut v = vm("(fn:f int[0..24]:a int[0..24]:b (requires (<= a b))
                      (let (s (type:str \"0123456789abcdef\" \"ghijklmn\")) (slice s a b)))");
    let whole = "0123456789abcdefghijklmn";
    for a in 0..=24 {
        for b in a..=24 {
            v.call("f", &[a, b]).unwrap();
            assert_eq!(v.result().text(), whole[a as usize..b as usize], "{a} {b}");
        }
    }
}

#[test]
fn nested_loops_give_back_what_they_took() {
    let log = Log::default();
    let src = "(extern nil:show str:text) (fn:f
        (for i 0 2 (for j 0 2 (for k 0 2 (show (type:str i j k)))
          (let (uint8:n 0) (while (< n 2) (show (type:str \"n\" n)) (set n (+ n 1))))))
        (if (= (len (type:str 1)) 1) (show \"end\")))";
    let limits = Limits { fuel: 3000, stack: 60, ..Limits::default() };
    let mut v = Instance::new(compile(src).unwrap(), show(&log), limits).unwrap();
    v.call("f", &[]).unwrap();
    let want: Vec<String> = (0..4)
        .flat_map(|x| [format!("{}{}0", x / 2, x % 2), format!("{}{}1", x / 2, x % 2), "n0".into(), "n1".into()])
        .chain(["end".into()])
        .collect();
    assert_eq!(*log.borrow(), want);
}

/// A name without a type is a constant, so later changes elsewhere cannot show.
#[test]
fn names_keep_their_value() {
    let set = "(fn:put str:t (if (> (len t) 0) (set (at t 0) 88)))";
    assert_eq!(text("(let (uint8[3]:a \"abc\" b a) (set (at a 0) 88) (type:str a b))"), "Xbcabc");
    assert_eq!(text("(let (uint8[3]:a \"abc\" b (slice a 0 2)) (set (at a 0) 88) (type:str a b))"), "Xbcab");
    assert_eq!(text(&format!("{set} (let (uint8[3]:a \"abc\" b (slice a 0 2)) (put a) (type:str a b))")), "Xbcab");
    assert_eq!(text(&format!("{set} (fn:f str:a str:b (let (w (slice a 0 (len a))) (put b) (type:str w a))) (let (uint8[2]:x \"xy\") (f x x))")), "xyXy");
    assert_eq!(text("(let (uint8[3]:a \"abc\") (let (b (if (= (at a 0) 97) a \"zzz\")) (set (at a 0) 88) b))"), "abc");
    assert_eq!(text("(let (uint8[3]:a \"abc\" uint8[3]:b a) (set (at a 0) 88) (type:str a b))"), "Xbcabc");
    fails("(let (uint8[3]:a \"ab\") a)", "the length of a is 3, but the length of this array is 2");
    fails("(let (uint1[1]:a \"a\") a)", "a holds uint1, but this array holds uint8");
}

#[test]
fn the_host_reads_arrays() {
    let seen = Rc::new(RefCell::new(Vec::new()));
    let log = seen.clone();
    let host = Host::new()
        .grant_with("int8:see int16[]:a bool[3]:b uint8:c", move |a| {
            let [Value::Array(x), Value::Array(y), Value::Number(n)] = a else { return Err("shape".into()) };
            let small = x.to_vec::<u8>();
            log.borrow_mut().push((x.iter().collect::<Vec<_>>(), small, y.holds_bools(), y.to_vec::<bool>().unwrap(), *n));
            if *n == 9 { Err("nine".into()) } else { Ok(x.len() as i64) }
        })
        .unwrap();
    let src = "(extern int8:see int16[]:list bool[3]:flags uint8:n)
        (fn:f uint8:n (let (int8[5]:a -7) (set (at a 2) n) (see (slice a 1 4) (type:bool[] true false true) n)))
        (fn:g uint8:n (see \"é\" (type:bool[3] false false true) n))";
    let src = src.replace("(set (at a 2) n)", "(set (at a 2) (clamp:int8 n))");
    let mut v = Instance::new(compile(&src).unwrap(), host, Limits::default()).unwrap();
    assert_eq!((v.call("f", &[5]), v.call("g", &[1])), (Ok(3), Ok(2)));
    assert_eq!(v.call("g", &[9]), Err(Trap::Host("nine".into())));
    let flags = [vec![true, false, true], vec![false, false, true]];
    assert_eq!(*seen.borrow(), [
        (vec![-7, 5, -7], None, true, flags[0].clone(), 5),
        (vec![0xC3, 0xA9], Some(vec![0xC3, 0xA9]), true, flags[1].clone(), 1),
        (vec![0xC3, 0xA9], Some(vec![0xC3, 0xA9]), true, flags[1].clone(), 9),
    ]);
    fails("(extern nil:show str:t) (show 5)", "t is uint8[], but this value is int4 [5..5]");
    fails("(extern nil:show uint8[4]:t) (show \"abc\")", "the length of t is 4, but the length of \"abc\" is 3");

    // `str` is another name for `uint8[]`, on both sides.
    let link = |wants: &str, grants: &str| {
        let host = Host::new().grant_with(grants, |_| Ok(0)).unwrap();
        Instance::new(compile(wants).unwrap(), host, Limits::default()).map(drop).map_err(|e| e.to_string())
    };
    assert_eq!(link("(extern nil:show uint8[]:t) (show \"a\")", "nil:show str"), Ok(()));
    assert!(link("(extern nil:show int8[]:t)", "nil:show str").unwrap_err().contains("the host grants (nil:show uint8[])"));
    let numbers = Host::new().grant("nil:show str:text", |_| Ok(0));
    assert!(numbers.err().unwrap().contains("show takes an array"));
}

/// What a script has already told the host stays told, whatever happens next.
#[test]
fn a_stopped_script_does_not_take_words_back() {
    let log = Log::default();
    let src = "(extern nil:show str:text) (fn:f int8:n (show \"start\") (show (type:str \"n = \" (check:int[0..5] n))) (while true 1))";
    let limits = Limits { fuel: 1000, ..Limits::default() };
    let mut v = Instance::new(compile(src).unwrap(), show(&log), limits).unwrap();
    assert_eq!(v.call("f", &[9]), Err(Trap::OutOfRange { value: 9 }));
    assert_eq!(v.call("f", &[3]), Err(Trap::OutOfFuel));
    assert_eq!(*log.borrow(), ["start", "start", "n = 3"]);
}

#[test]
fn text_obeys_the_limits() {
    let limits = Limits { stack: 200, fuel: 50_000_000, ..Limits::default() };
    let run = |src: &str, n: i64| {
        let src = format!("(extern nil:show str:text) (show \"\") {src}").replace("(show \"\") (fn", "(fn");
        let mut v = Instance::new(compile(&src).unwrap(), show(&Log::default()), limits).unwrap();
        let r = v.call("f", &[n]);
        (r, v.fuel_used())
    };
    // A step of a loop gives back what it took: this would need megabytes.
    for body in [
        "(for i 0 n (show (type:str i \" of \" n)))",
        "(let (uint24:i 0) (while (< i n) (show (type:str i \" of \" n)) (set i (+ i 1))))",
        "(for i 0 n (for j 0 2 (show (name i))) (let (uint8[9]:a 1 b (slice a 0 3)) (set (at a 0) 2) (show b)))",
        "(let (uint24:i 0) (while (and (!= (name i) \"77777\") (< i n)) (set i (+ i 1))))",
        "(for i 0 n (line i))",
    ] {
        let src = format!("(fn:name uint24:i (type:str i)) (fn:line uint24:i (show (type:str i \" of \" 9))) (fn:f uint16:n {body} 1)");
        assert_eq!(run(&src, 20_000).0, Ok(1), "{body}");
    }
    // Without a loop to give it back, or with a result that keeps growing, the
    // stack ends like for any recursion.
    let double = "(fn:double str:s uint8:n (if (= n 0) (len s) (double (type:str s s) (- n 1)))) (fn:f uint8:n (double \"ab\" n))";
    assert_eq!(run(double, 8).0, Ok(512));
    assert_eq!(run(double, 9).0, Err(Trap::StackOverflow));
    assert_eq!(run(double, 200).0, Err(Trap::StackOverflow));
    // Registers and the arena grow towards each other and must not cross.
    let x = "x".repeat(1200);
    let big = "(fn:big uint8:x (let (uint8[800]:z x) (at z 0)))";
    assert_eq!(run(&format!("{big} (fn:f uint8:n (let (s (type:str \"{x}\")) (at s 5)))"), 7).0, Ok(120));
    assert_eq!(run(&format!("{big} (fn:f uint8:n (let (s (type:str \"{x}\") b (big n)) (at s 5)))"), 7).0, Err(Trap::StackOverflow));
    assert_eq!(run("(fn:f uint8:n (let (uint8[800]:a n s (type:str a a)) (at a 5)))", 7).0, Err(Trap::StackOverflow));
    assert_eq!(run("(fn:f uint8:n (let (uint8[800]:a n s (type:str a)) (set (at a 5) 1) (at s 5)))", 7).0, Err(Trap::StackOverflow));
    assert_eq!(run("(fn:f uint8:n (let (uint8[700]:a n s (type:str a)) (set (at a 5) 1) (at s 5)))", 7).0, Ok(7));
    // A function leaves only its result, not what it needed on the way.
    let brief = format!("(fn:brief uint8:n (slice (type:str \"{x}\" n) 0 1)) (fn:f uint8:n (len (type:str{})))", " (brief n)".repeat(20));
    assert_eq!(run(&brief, 7).0, Ok(20));
    // Copying and comparing cost fuel by the element.
    let long = format!("(fn:f uint24:n (let (uint8[500]:a 7 uint8[500]:b a) (for i 0 n (if (= a b) 1)) 1)) (fn:g (show \"{}\"))", "x".repeat(900));
    let (few, many) = (run(&long, 10).1, run(&long, 110).1);
    assert!(many - few >= 50_000, "{few} {many}");
    // Constants have a place of their own beside the limit.
    assert_eq!(run(&format!("(fn:f uint8:n (len \"{}\"))", "x".repeat(5000)), 0).0, Ok(5000));
}

/// Bytecode may come from anywhere, so the VM checks what the compiler proves.
#[test]
fn hand_made_bytecode_is_held_to_the_rules() {
    let any = Type::Int { lo: i64::MIN, hi: i64::MAX };
    let byte = Elem::Int { lo: 0, hi: 255 };
    let small: Sig = "nil:tell int[0..5][] bool[2]".parse().unwrap();
    let op = Op::new;
    let func = |name: &str, code: Vec<Op>| Func {
        sig: Sig { name: name.into(), params: vec![any; 3], ret: any, structs: vec![] }, nregs: 6, guard: None, code,
    };
    let ret = op(Code::Ret, 0, 0, 0);
    let m = Module {
        consts: vec![ArrayRef::layout(byte, 8).at(0).0],
        data: vec![0x0807_0605_0403_0201],
        hosts: vec![small],
        funcs: vec![
            func("read", vec![op(Code::LdK, 3, 0, 0), op(Code::Load, 0, 3, 0), ret]),
            func("store", vec![op(Code::LdK, 3, 0, 0), op(Code::Store, 3, 0, 1), ret]),
            func("fill", vec![op(Code::LdK, 3, 0, 0), op(Code::Fill, 3, 0, 0), ret]),
            func("copy", vec![op(Code::LdK, 3, 0, 0), op(Code::Slice, 4, 3, 0), op(Code::Copy, 4, 2, 0), ret]),
            func("slice", vec![op(Code::LdK, 3, 0, 0), op(Code::Slice, 4, 3, 0), op(Code::Len, 0, 4, 0), ret]),
            func("tell", vec![op(Code::Host, 0, 0, 0), ret]),
            func("back", vec![op(Code::Release, 0, 0, 0), op(Code::Mark, 0, 0, 0), ret]),
        ],
        ..Module::default()
    };
    let heard = Log::default();
    let log = heard.clone();
    let host = Host::new()
        .grant_with("nil:tell int[0..5][] bool[2]", move |a| {
            let [Value::Array(x), Value::Array(y)] = a else { panic!("shape") };
            log.borrow_mut().push(format!("{} {}", x.len(), y.len()));
            Ok(0)
        })
        .unwrap();
    let mut v = Instance::new(m, host, Limits { stack: 50, ..Limits::default() }).unwrap();
    let constant = |v: &mut Instance| (0..8).map(|i| v.call("read", &[i, 0, 0]).unwrap()).collect::<Vec<_>>();
    // Constants stay what they are, now and in the next call.
    assert!(v.call("store", &[3, 99, 0]).is_err());
    assert!(v.call("fill", &[99, 0, 0]).is_err());
    let other = ArrayRef::layout(byte, 8).at(1).0;
    assert!(v.call("copy", &[0, 8, other]).is_err());
    assert_eq!(constant(&mut v), [1, 2, 3, 4, 5, 6, 7, 8]);
    // Slices stay inside.
    for (from, to, want) in [(0, 8, Some(8)), (3, 3, Some(0)), (8, 8, Some(0)), (0, 9, None), (-1, 3, None), (5, 4, None),
                             (9, 9, None), (i64::MIN, i64::MAX, None), (i64::MAX, i64::MIN, None)] {
        assert_eq!(v.call("slice", &[from, to, 0]).ok(), want, "{from} {to}");
    }
    // The host only hears what its signature allows.
    let bytes = |from: i64, n: u32| ArrayRef::layout(byte, n).0 | from << 28;
    let two = ArrayRef::layout(Elem::Bool, 2).0;
    v.call("tell", &[bytes(0, 5), two, 0]).unwrap();
    for (a, b) in [(bytes(0, 6), two), (bytes(0, 5), ArrayRef::layout(Elem::Bool, 3).0), (bytes(0, 5), bytes(1, 2)),
                   (bytes(1 << 30, 1), two), (-1, two)] {
        assert!(v.call("tell", &[a, b, 0]).is_err(), "{a:x} {b:x}");
    }
    assert_eq!(*heard.borrow(), ["5 2"]);
    // A mark can only give back what was taken.
    assert_eq!(v.call("back", &[51, 0, 0]), Ok(51));
    for mark in [50, 52, 0, -1, i64::MAX] {
        assert_eq!(v.call("back", &[mark, 0, 0]), Err(Trap::OutOfRange { value: mark }));
    }
}

/// Random programs over texts, run by the VM and by a model that copies on every
/// step. Any mix-up of registers, slices and freed memory shows as a difference.
#[test]
fn programs_agree_with_a_model() {
    struct Rng(u64);
    impl Rng {
        fn n(&mut self, n: u64) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0 % n
        }
    }
    const HELPERS: &str = "(extern nil:show str:text)
        (fn:part str:t uint8:a uint8:b (if (and (<= a b) (<= b (len t))) (slice t a b) t))
        (fn:twice str:t (type:str t t))
        (fn:pick str:a str:b (if (= a b) \"same\" (if (> (len a) (len b)) a b)))
        (fn:rest str:t (if (= (len t) 0) \"-\" (slice t 1 (len t))))
        (fn:blot str:t uint8:i (if (< i (len t)) (set (at t i) 35)))
        (fn:back str:t (if (= (len t) 0) \"\" (type:str (back (slice t 1 (len t))) (slice t 0 1))))";
    fn part(t: &str, a: usize, b: usize) -> String {
        if a <= b && b <= t.len() { t[a..b].into() } else { t.into() }
    }
    /// Writes a random expression to `src` and returns its value. `vars` are the
    /// names in scope; those with `true` can be changed.
    fn expr(r: &mut Rng, vars: &mut Vec<(String, String, bool)>, log: &mut Vec<String>, src: &mut String, depth: u32) -> String {
        let kind = if depth == 0 { r.n(3) } else { r.n(15) };
        macro_rules! sub { () => { expr(r, vars, log, src, depth - 1) }; }
        match kind {
            0 => {
                let t: String = (0..r.n(12)).map(|_| (b'a' + r.n(3) as u8) as char).collect();
                *src += &format!("{t:?}");
                t
            }
            1 | 2 => match r.n(vars.len() as u64 + 1) as usize {
                0 => { *src += "\"v\""; "v".into() }
                i => { *src += &vars[i - 1].0; vars[i - 1].1.clone() }
            },
            3 | 4 => {
                *src += "(type:str ";
                let a = sub!();
                let n = r.n(300) as i64 - 100;
                *src += &format!(" {n} ");
                let b = sub!();
                *src += ")";
                format!("{a}{n}{b}")
            }
            5 | 6 => {
                *src += "(part ";
                let t = sub!();
                let (a, b) = (r.n(6) as usize, r.n(12) as usize);
                *src += &format!(" {a} {b})");
                part(&t, a, b)
            }
            7 => {
                let f = ["twice", "rest", "back"][r.n(3) as usize];
                *src += &format!("({f} ");
                let t = sub!();
                *src += ")";
                match f {
                    "twice" => format!("{t}{t}"),
                    "rest" => if t.is_empty() { "-".into() } else { t[1..].into() },
                    _ => t.chars().rev().collect(),
                }
            }
            8 => {
                *src += "(pick ";
                let a = sub!();
                *src += " ";
                let b = sub!();
                *src += ")";
                if a == b { "same".into() } else if a.len() > b.len() { a } else { b }
            }
            9 | 10 => {
                let op = ["=", "!="][r.n(2) as usize];
                *src += &format!("(if ({op} ");
                let quiet = &mut Vec::new();
                let a = expr(r, vars, quiet, src, 0);
                *src += " ";
                let b = expr(r, vars, quiet, src, 0);
                *src += ") ";
                let yes = (a == b) == (op == "=");
                // Only one branch runs; the other must leave no trace.
                let saved = vars.clone();
                let mut dead = Vec::new();
                let x = expr(r, vars, if yes { &mut *log } else { &mut dead }, src, depth - 1);
                let after = std::mem::replace(vars, saved);
                *src += " ";
                let mut other = vars.clone();
                let y = expr(r, &mut other, if yes { &mut dead } else { log }, src, depth - 1);
                *src += ")";
                *vars = if yes { after } else { other };
                if yes { x } else { y }
            }
            11 | 12 => {
                // A constant name for some value.
                let name = format!("n{}", vars.len());
                *src += &format!("(let ({name} ");
                let v = sub!();
                *src += ") ";
                vars.push((name, v, false));
                let out = sub!();
                vars.pop();
                *src += ")";
                out
            }
            13 => {
                // A variable that changes while other names may look at it.
                let name = format!("m{}", vars.len());
                let t: String = (0..1 + r.n(9)).map(|_| (b'p' + r.n(4) as u8) as char).collect();
                *src += &format!("(let (uint8[{}]:{name} {t:?} k{} ", t.len(), vars.len());
                vars.push((name.clone(), t.clone(), true));
                let k = expr(r, vars, &mut Vec::new(), src, 0);
                vars.push((format!("k{}", vars.len() - 1), k, false));
                *src += ") ";
                let at = r.n(12) as usize;
                *src += &format!("(blot {name} {at}) ");
                if at < t.len() {
                    let m = vars.len() - 2;
                    vars[m].1.replace_range(at..at + 1, "#");
                }
                let out = sub!();
                vars.truncate(vars.len() - 2);
                *src += ")";
                out
            }
            _ => {
                // A loop that shows something at each step.
                let n = r.n(4);
                *src += &format!("(do (for i{} 0 {n} (show ", vars.len());
                let mut once = Vec::new();
                let frozen: Vec<_> = vars.iter().map(|(a, b, _)| (a.clone(), b.clone(), false)).collect();
                let v = expr(r, &mut frozen.clone(), &mut once, src, depth - 1);
                *src += ")) ";
                for _ in 0..n {
                    log.extend(once.iter().cloned());
                    log.push(v.clone());
                }
                let out = sub!();
                *src += ")";
                out
            }
        }
    }
    let total = std::thread::scope(|s| {
        let jobs: Vec<_> = (1..=8u64)
            .map(|k| {
                s.spawn(move || {
                    let mut r = Rng(k.wrapping_mul(0x9E37_79B9_7F4A_7C15));
                    let mut done = 0;
                    while done < 500 {
                        let (mut src, mut want_log) = (String::new(), Vec::new());
                        let want = expr(&mut r, &mut vec![("s".into(), "seed".into(), false)], &mut want_log, &mut src, 4);
                        let program = format!("{HELPERS} (fn:f str:s {src})");
                        let module = match compile(&program) {
                            Ok(m) => m,
                            // Showing or changing inside an operand is a matter of order.
                            Err(e) if e.to_string().contains("inside an operand") => continue,
                            Err(e) => panic!("{program}\n{e}"),
                        };
                        let log = Log::default();
                        let mut v = Instance::new(module, show(&log), Limits { stack: 60_000, ..Limits::default() }).unwrap();
                        let mut seed = *b"seed";
                        v.call_with("f", [Arg::from(&mut seed)]).unwrap_or_else(|t| panic!("{program}\n{t}"));
                        assert_eq!((v.result().text(), &*log.borrow()), (want, &want_log), "{program}");
                        done += 1;
                    }
                    done
                })
            })
            .collect();
        jobs.into_iter().map(|j| j.join().unwrap()).sum::<i32>()
    });
    assert_eq!(total, 4000);
}
