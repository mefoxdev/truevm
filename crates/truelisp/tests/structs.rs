//! Structs: declaration, fields, what is proved about them, arrays of them, the host.
use std::cell::RefCell;
use std::rc::Rc;
use truelisp::compile;
use truevm::{Arg, ArrayRef, Code, Count, Elem, Func, Host, Instance, Item, Limits, LinkError, Module, Op, Sig, Struct, Trap, Type, Value};

const PLAYER: &str = "(struct:player str[..16]:name int[0..100]:hp uint16:coins bool:hero uint4[3]:bag)
    (fn:new str:name (requires (<= (len name) 16)) (ensures (= (at:hp result) 100)) (type:player name 100 0 false (type:uint4[] 1 2 3)))";

fn vm(src: &str) -> Instance {
    let module = compile(src).unwrap_or_else(|e| panic!("{src}\n{e}"));
    Instance::new(module, Host::new(), Limits::default()).unwrap()
}
fn number(src: &str) -> i64 {
    vm(&format!("{PLAYER} {src}")).call("main", &[]).unwrap_or_else(|t| panic!("{src}\n{t}"))
}
fn text(src: &str) -> String {
    let mut v = vm(&format!("{PLAYER} {src}"));
    v.call("main", &[]).unwrap_or_else(|t| panic!("{src}\n{t}"));
    v.result().text()
}
fn ok(src: &str) {
    vm(&format!("{PLAYER} {src}"));
}
fn fails(src: &str, why: &str) {
    match compile(&format!("{PLAYER} {src}")) {
        Ok(_) => panic!("compiled: {src}"),
        Err(e) => assert!(e.to_string().contains(why), "{src}\n{e}\nwanted: {why}"),
    }
}

#[test]
fn declarations() {
    for (bad, why) in [
        ("(struct:empty)", "has no fields"), ("(struct player int8:a)", "a struct needs a name"),
        ("(struct:player int8:a)", "player is already defined"), ("(struct:s int8:a int16:a)", "field a is repeated"),
        ("(struct:s int8)", "expected type:field"), ("(struct:s str:a)", "a text inside a struct needs a limit"),
        ("(struct:s player:p)", "a field cannot be a struct yet"), ("(struct:s uint8[]:a)", "needs a limit"),
        ("(struct:s int8[]:a)", "cannot be the type of a field"), ("(struct:s str[..0]:a)", "expected str[..n]"),
        ("(struct:int8 int8:a)", "cannot be the name"), ("(struct:s int64[70000]:a)", "is too big"),
        ("(fn:f (struct:s int8:a) 1)", "declared at the top level"), ("(fn:f str[..5]:a 1)", "can only be a field of a struct"),
        ("(fn:f player[0]:a 1)", "the length must be"), ("(extern player:get)", "cannot return an array or a struct"),
        (&format!("(struct:{} int8:a)", "x".repeat(41)), "at most 40 bytes"),
    ] {
        fails(bad, why);
    }
    // The order of declarations does not matter.
    assert_eq!(number("(fn:f dog:d (at:age d)) (f (type:dog 3)) (struct:dog uint8:age)"), 3);
}

#[test]
fn making_reading_and_setting() {
    assert_eq!(text("(at:name (new \"Лиса\"))"), "Лиса");
    assert_eq!(number("(at (at:bag (new \"\")) 2)"), 3);
    assert_eq!(number("(let (player:p (new \"a\")) (set (at:coins p) 7) (set (at:hero p) true) (if (at:hero p) (at:coins p) 0))"), 7);
    assert_eq!(text("(let (player:p (new \"long name\")) (set (at:name p) (slice (at:name p) 5 (check:int[5..9] (len (at:name p))))) (type:str (at:name p) \"|\" (len (at:name p))))"), "name|4");
    assert_eq!(number("(let (player:p (new \"a\")) (set (at (at:bag p) 1) 15) (set (at (at:bag p) 0) 0) (+ (at (at:bag p) 0) (at (at:bag p) 1) (at (at:bag p) 2)))"), 18);
    assert_eq!(number("(let (player:p (new \"a\")) (set (at:bag p) (type:uint4[] 4 5 6)) (at (at:bag p) 1))"), 5);
    for (bad, why) in [
        ("(type:player \"a\" 1)", "player has 5 fields (name, hp, coins, hero, bag), but 2 values are given"),
        ("(type:player \"a\" 101 0 false (type:uint4[] 1 2 3))", "player:hp is int8 [0..100], but this value can be int8 [101..101]"),
        ("(type:player \"a\" 1 0 false (type:uint4[] 1 2))", "the length of player:bag is 3, but the length of this array is 2"),
        ("(type:player \"a\" 1 0 false (type:uint8[] 1 2 99))", "player:bag holds uint4, but this array holds uint8"),
        ("(type:player \"12345678901234567\" 1 0 false (type:uint4[] 1 2 3))", "has room for 16 bytes, but this text has 17"),
        ("(fn:f str:s (let (player:p (new \"\")) (set (at:name p) s)))", "this text may have more. Test it first: (if (<= (len s) 16) ..)"),
        ("(at:hq (new \"\"))", "player has no field \"hq\", only name, hp, coins, hero, bag"), ("(at:hp 5)", "5 is int4 [5..5], not a struct"),
        ("(let (p (new \"\")) (set (at:hp p) 1))", "set changes a field, but p is constant"),
        ("(set (at:hp (new \"\")) 1)", "needs an array that has a name"), ("(let (player:p (new \"\")) (set p p))", "p is a struct; set one field"),
        ("(+ 1 (new \"\"))", "found a struct, player: take a field with (at:FIELD"), ("(at (new \"\") 0)", "is player, not an array"),
        ("(let (player:p (new \"\")) (+ 1 (do (set (at:hp p) 1) 1)))", "p is set inside an operand"),
        ("(type:str (new \"\"))", "text is made of other texts and numbers, but this is player"),
    ] {
        fails(bad, why);
    }
    ok("(fn:f str:s player:p (if (<= (len s) 16) (set (at:name p) s)))");
}

/// Names hold values: a constant never changes, equal contents are equal.
#[test]
fn values() {
    assert_eq!(number("(let (player:p (new \"a\") q p r (at:name p)) (set (at:hp p) 1) (set (at:name p) \"b\") (if (= r \"a\") (- (at:hp q) (at:hp p)) 0))"), 99);
    assert_eq!(number("(fn:make str:s (requires (<= (len s) 16)) (let (player:p (new \"0123456789\")) (set (at:name p) s) (set (at (at:bag p) 1) 9) p)) (fn:dirt uint8:x (let (uint8[200]:z x) (at z 9)))
        (if (and (= (make \"ab\") (do (dirt 255) (make \"ab\"))) (!= (make \"ab\") (make \"ac\"))) 1 0)"), 1);
    // A shorter text leaves nothing of the longer one behind.
    assert_eq!(number("(let (player:p (new \"0123456789abcdef\")) (set (at:name p) \"ab\") (if (= p (new \"ab\")) 1 0))"), 1);
    assert_eq!(number("(fn:cut player:p (type:player (at:name p) 1 2 true (at:bag p))) (at:coins (cut (new \"z\")))"), 2);
}

#[test]
fn fields_are_known_to_the_prover() {
    let hit = "(fn:hit player:p int[0..100]:n (requires (<= n (at:hp p))) (ensures (<= (at:hp p) 100)) (set (at:hp p) (- (at:hp p) n)))";
    let heal = "(fn:heal player:p (requires (< (at:hp p) 100)) (ensures (> (at:hp p) 0)) (set (at:hp p) (+ (at:hp p) 1)))";
    ok("(fn:f player:p (if (> (at:hp p) 0) (/ 100 (at:hp p)) 0))");
    ok("(fn:f player:p (if (and (> (at:hp p) 0) (< (at:coins p) (at:hp p))) (type:int[1..100] (- (at:hp p) (at:coins p))) 1))");
    fails("(fn:f player:p (/ 100 (at:hp p)))", "cannot prove the divisor is not 0");
    ok(&format!("{hit} (let (player:p (new \"a\")) (hit p 100))"));
    fails(&format!("{hit} (fn:f player:p (hit p 1))"), "hit requires: cannot prove");
    fails(&format!("{hit} (let (player:p (new \"a\")) (hit p 60) (hit p 60))"), "hit requires: cannot prove");
    // What the callee ensures about a struct it has changed is known afterwards.
    ok(&format!("{heal} (let (player:p (new \"a\")) (set (at:hp p) 0) (heal p) (/ 1 (at:hp p)))"));
    fails(&format!("{heal} (let (player:p (new \"a\")) (heal p))"), "heal requires: this is false");
    // A result is known through ensures, too.
    ok("(fn:rich (ensures (= (at:coins result) 9)) (let (player:p (new \"a\")) (set (at:coins p) 9) p)) (/ 1 (at:coins (rich)))");
    // Setting one field leaves the others alone, a loop forgets what it changes.
    ok("(fn:f player:p (if (> (at:hp p) 5) (do (set (at:coins p) 0) (/ 1 (at:hp p))) 0))");
    fails("(fn:f player:p (if (> (at:hp p) 5) (do (for i 0 9 (set (at:hp p) i)) (/ 1 (at:hp p))) 0))", "divisor");
    ok("(fn:f player:p uint8:n (for i 0 n (invariant (> (at:hp p) 0)) (set (at:hp p) 7)) 1)".replace("(for i", "(set (at:hp p) 1) (for i").as_str());
    ok("(fn:f player:p bool:b (if b (set (at:hp p) 1) (set (at:hp p) 9)) (/ 1 (at:hp p)))");
}

/// Two parameters can be one struct, so writing to one changes what is known of
/// the other.
#[test]
fn two_names_for_one_struct() {
    fails("(fn:f player:p player:q (if (> (at:hp p) 0) (do (set (at:hp q) 0) (/ 1 (at:hp p))) 0))", "divisor");
    fails("(fn:f player:p player[]:t (if (and (> (at:hp p) 0) (> (len t) 0)) (do (set (at:hp (at t 0)) 0) (/ 1 (at:hp p))) 0))", "divisor");
    fails("(fn:zero player:x (set (at:hp x) 0)) (fn:f player:p player:q (if (> (at:hp p) 0) (do (zero q) (/ 1 (at:hp p))) 0))", "divisor");
    fails("(fn:g player:a player:b (requires (> (at:hp a) 0)) (ensures (> (at:hp a) 0)) (set (at:hp b) 0))", "ensures: cannot prove");
    fails("(fn:f player:p player[]:t player:q (if (and (> (at:hp p) 0) (> (len t) 0)) (do (set (at t 0) q) (/ 1 (at:hp p))) 0))", "divisor");
    // Different variables are different structs.
    ok("(fn:zero player:x (set (at:hp x) 0)) (let (player:p (new \"a\") player:q p) (zero q) (/ 1 (at:hp p)))");
    assert_eq!(number("(fn:both player:a player:b (set (at:hp a) 10) (set (at:hp b) (+ (check:int[0..50] (at:hp b)) 1)))
        (let (player:p (new \"a\")) (both p p) (at:hp p))"), 11);
    fails("(fn:both player:a player:b (ensures (= (at:hp a) 10)) (set (at:hp a) 10) (set (at:hp b) 1))", "cannot prove");
}

#[test]
fn arrays_of_structs() {
    let team = "(let (player[4]:t (new \"x\")) (for i 0 4 (set (at:coins (at t i)) (* i 10)))";
    assert_eq!(number(&format!("{team} (+ (at:coins (at t 3)) (len t)))")), 34);
    assert_eq!(number(&format!("{team} (set (at t 0) (at t 3)) (set (at:coins (at t 3)) 1) (at:coins (at t 0)))")), 30);
    assert_eq!(number(&format!("{team} (let (s (slice t 1 3)) (+ (* 100 (len s)) (at:coins (at s 1)))))")), 220);
    assert_eq!(number(&format!("(fn:sum player[]:t (let (uint32:s 0) (for i 0 (len t) (set s (clamp:uint32 (+ s (at:coins (at t i)))))) (+ s (len t)))) {team} (sum (slice t 1 4)))")), 63);
    assert_eq!(number("(len (type:player[] (new \"a\") (new \"b\")))"), 2);
    assert_eq!(number("(if (= (type:player[] (new \"a\") (new \"b\")) (type:player[2] (new \"a\") (new \"b\"))) (len (type:player[])) 5)"), 0);
    assert_eq!(text("(fn:last player[]:t (requires (> (len t) 0)) (at t (- (len t) 1))) (at:name (last (type:player[] (new \"a\") (new \"b\"))))"), "b");
    fails("(fn:f player[]:t uint8:i (at:hp (at t i)))", "cannot prove the index is inside t");
    fails("(fn:f player[]:t (at:hp t))", "t is an array, player[]: take one struct with (at t i)");
    fails("(fn:f player:p 1) (f (type:player[] (new \"a\")))", "p is player, but this value is player[1]");
    fails("(struct:dog uint8:age) (fn:f dog:p 1) (f (new \"a\"))", "p is dog, but this value is player");
    fails("(let (player[]:t (new \"a\")) 1)", "how long is t? Write the length, for example player[10]:t");
}

#[test]
fn structs_and_the_host() {
    let decl = "(struct:player str[..16]:name int[0..100]:hp uint16:coins bool:hero uint4[3]:bag)";
    let seen = Rc::new(RefCell::new(Vec::new()));
    let log = seen.clone();
    let st = Struct::parse(decl).unwrap();
    let shape = st.clone();
    let host = Host::new()
        .grant_with(&format!("nil:save player[]:team uint8:n player:p {decl}"), move |a| {
            let [Value::Array(team), Value::Number(n), Value::Array(p)] = a else { panic!("shape") };
            let slots: Vec<i64> = team.iter().chain(p.iter()).collect();
            log.borrow_mut().push(format!("{n} {}", slots.chunks(shape.slots()).map(|s| shape.show(s)).collect::<String>()));
            Ok(0)
        })
        .unwrap();
    let src = format!("{PLAYER} (extern nil:save player[]:t uint8:n player:p)
        (fn:f player:p player[2]:t uint8:how (set (at:coins p) 5) (save t how p) (set (at:hero (at t 1)) true)
          (if (= how 1) (while true 1)) (if (= how 2) (check:int[0..1] (+ 1 (at:coins p)))) (type:player[] p (at t 1)))");
    let mut v = Instance::new(compile(&src).unwrap(), host, Limits { fuel: 10_000, ..Limits::default() }).unwrap();
    let item = |hp| [Item::Text("Лиса".into()), Item::Number(hp), Item::Number(1), Item::Bool(false), Item::Array(vec![1, 0, 15])];
    let fox = st.pack(&item(50)).unwrap();
    assert_eq!((fox.len(), st.slots(), st.unpack(&fox)), (7, 7, item(50).to_vec()));
    let (mut p, mut t) = (fox.clone(), [fox.clone(), fox.clone()].concat());
    for how in [1, 2] {
        assert!(v.call_with("f", [(&mut p).into(), (&mut t).into(), how.into()]).is_err());
        assert_eq!((&p, &t), (&fox, &[fox.clone(), fox.clone()].concat()));
    }
    assert_eq!(v.call_with("f", [(&mut p).into(), (&mut t).into(), 0.into()]), Ok(2));
    assert_eq!((st.show(&p), st.show(&t[7..])), ("(type:player \"Лиса\" 50 5 false [1, 0, 15])".into(), "(type:player \"Лиса\" 50 1 true [1, 0, 15])".into()));
    assert_eq!(v.result().iter().collect::<Vec<_>>(), [p.clone(), t[7..].to_vec()].concat());
    assert_eq!(seen.borrow()[2], "0 (type:player \"Лиса\" 50 1 false [1, 0, 15])(type:player \"Лиса\" 50 1 false [1, 0, 15])(type:player \"Лиса\" 50 5 false [1, 0, 15])");

    // Every field is checked on the way in, and the shape before that.
    for (slot, bad) in [(0, 17), (0, -1), (3, 101), (4, 65536), (5, 2)] {
        let mut broken = fox.clone();
        broken[slot] = bad;
        assert_eq!(v.call_with("f", [(&mut broken).into(), (&mut t).into(), 0.into()]), Err(Trap::OutOfRange { value: bad }), "{slot}");
    }
    let wrong = |v: &mut Instance, a: Arg, b: Arg| v.call_with("f", [a, b, 0.into()]).unwrap_err().to_string();
    assert_eq!(wrong(&mut v, (&mut p[..6]).into(), 0.into()), "argument 1 must be player, but it is an array of 6");
    assert_eq!(wrong(&mut v, (&mut p).into(), (&mut fox.clone()).into()), "argument 2 must be player[2], but it is an array of 7");
    assert_eq!(wrong(&mut v, 5.into(), 0.into()), "argument 1 must be player, but it is a number");
    // Dirt after the end of a text or an array does not make structs different.
    let mut same = vm(&format!("{PLAYER} (fn:same player:a player:b (= a b))"));
    let mut dirty = fox.clone();
    (dirty[2], dirty[6]) = (0x7777, dirty[6] | 0x7000);
    assert_eq!(same.call_with("same", [(&mut fox.clone()).into(), (&mut dirty).into()]), Ok(1));

    // A host with other fields is refused.
    let link = |sig: &str| {
        let host = Host::new().grant_with(sig, |_| Ok(0)).unwrap();
        Instance::new(compile(&format!("{PLAYER} (extern nil:save player:p) (fn:f player:p (save p))")).unwrap(), host, Limits::default()).map(drop).map_err(|e| e.to_string())
    };
    assert_eq!(link(&format!("nil:save player {decl}")), Ok(()));
    let e = link(&format!("nil:save player {}", decl.replace("uint16", "uint8"))).unwrap_err();
    assert!(e.contains("uint16:coins") && e.contains("uint8:coins"), "{e}");
    assert!(Host::new().grant_with("nil:save player:p", |_| Ok(0)).err().unwrap().contains("unknown type player"));
    for (items, why) in [(item(101), "101 does not fit"), ([Item::Number(1), Item::Number(1), Item::Number(1), Item::Bool(true), Item::Array(vec![])], "player:name must be str[..16]")] {
        assert!(st.pack(&items).unwrap_err().contains(why));
    }
    // Structs survive bytecode.
    let m = compile(&src).unwrap();
    assert_eq!(truevm::Module::decode(&m.encode()).unwrap(), m);
}

/// Bytecode may come from anywhere: it stays inside the struct, and what it leaves
/// in a field is checked before the host sees it.
#[test]
fn hand_made_bytecode_is_held_to_the_types() {
    let any = Type::Int { lo: i64::MIN, hi: i64::MAX };
    let byte = Elem::Int { lo: 0, hi: 255 };
    let st = Struct::parse("(struct:s int[0..9]:a str[..8]:t uint8:b)").unwrap(); // slots: a, length, bytes, b
    let one = Type::Struct { id: 0, count: Count::One };
    let op = Op::new;
    let sig = |name: &str, params| Sig { name: name.into(), params, ret: any, structs: vec![st.clone()] };
    let func = |name: &str, code: Vec<Op>| Func { sig: sig(name, vec![one, any, any]), nregs: 6, guard: None, code };
    let ret = op(Code::Ret, 0, 0, 0);
    let at = |len, slot| ArrayRef::layout(byte, len).at(slot).0;
    let m = Module {
        // The text; one that would begin at `b`; a layout, and one that does not fit.
        consts: vec![at(8, 1), at(8, 3), at(24, 2), at(8, 2)],
        funcs: vec![
            func("put", vec![op(Code::Mov, 3, 0, 0), op(Code::LdI, 4, 0, 0), op(Code::Store, 3, 1, 2), op(Code::Mov, 0, 4, 0), ret]),
            // Puts the right length back, or the damage would be noticed at the end.
            func("text", vec![
                op(Code::Store, 0, 1, 2), op(Code::Text, 3, 0, 0), op(Code::Len, 4, 3, 0), Op::ldi(2, 2),
                op(Code::Store, 0, 1, 2), op(Code::Mov, 0, 4, 0), ret,
            ]),
            func("far-text", vec![op(Code::Text, 3, 0, 1), op(Code::Len, 0, 3, 0), ret]),
            func("inner", vec![op(Code::Inner, 3, 0, 3), op(Code::Load, 0, 3, 1), ret]),
            func("far-inner", vec![op(Code::Inner, 3, 0, 2), op(Code::LdI, 0, 0, 0), ret]),
            // Register 1 holds a made-up reference to a text of any length.
            func("set-text", vec![op(Code::SetText, 0, 1, 0), op(Code::LdI, 0, 0, 0), ret]),
            func("get", vec![op(Code::Get, 0, 0, 4), ret]),
        ],
        ..Module::default()
    };
    let mut v = Instance::new(m.clone(), Host::new(), Limits::default()).unwrap();
    let good = [5, 2, 0x6261, 7];
    let mut call = |name: &str, a: i64, b: i64| {
        let mut slots = good;
        let r = v.call_with(name, [(&mut slots).into(), a.into(), b.into()]);
        assert!(r.is_ok() || slots == good, "{name}");
        (r.ok(), slots)
    };
    assert_eq!(call("put", 0, 9), (Some(0), [9, 2, 0x6261, 7]));
    for (slot, bad) in [(0, 10), (0, -1), (1, 9), (1, -1), (3, 256)] {
        assert_eq!(call("put", slot, bad).0, None, "{slot} {bad}");
    }
    assert_eq!((call("text", 1, 3).0, call("text", 1, 9).0, call("text", 1, -1).0), (Some(3), None, None));
    assert_eq!((call("far-text", 0, 0).0, call("far-inner", 0, 0).0, call("get", 0, 0).0), (None, None, None));
    assert_eq!((call("inner", 1, 0).0, call("inner", 8, 0).0), (Some(0x62), None));
    // The struct itself lies at slot 0 of the stack: its own bytes serve as a text.
    assert_eq!(call("set-text", at(8, 2), 0), (Some(0), [5, 8, 0x6261, 7]));
    assert_eq!(call("set-text", at(1, 2), 0), (Some(0), [5, 1, 0x61, 7]));
    assert_eq!(call("set-text", at(9, 2), 0).0, None);
    // Signatures and structs that cannot be.
    let refused = |sig: Sig| {
        let f = Func { sig, ..m.funcs[0].clone() };
        matches!(Instance::new(Module { funcs: vec![f], ..m.clone() }, Host::new(), Limits::default()), Err(LinkError::Verify(_)))
    };
    assert!(!refused(sig("f", vec![one, any, any])));
    assert!(refused(Sig { structs: vec![], ..sig("f", vec![one, any, any]) }));
    assert!(refused(Sig { structs: vec![Struct { name: "s".into(), fields: vec![] }], ..sig("f", vec![one, any, any]) }));
}
