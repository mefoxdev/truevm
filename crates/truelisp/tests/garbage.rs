//! Hosts compile text typed by users, so the compiler must survive anything.
use std::time::{Duration, Instant};

const SOURCES: &[&str] = &[
    include_str!("../../../examples/contracts.tl"),
    include_str!("../../../examples/mod.tl"),
    include_str!("../../../examples/arrays.tl"),
    include_str!("../../../examples/text.tl"),
    include_str!("../../../examples/structs.tl"),
    include_str!("../../../examples/embed/player.tl"),
    include_str!("../../../bench/bench.tl"),
    include_str!("scripts/ball.tl"),
    include_str!("scripts/life.tl"),
    include_str!("scripts/plasma.tl"),
];

fn tokens(src: &str) -> Vec<String> {
    let mut out = Vec::new();
    for line in src.lines() {
        let code = line.split(';').next().unwrap_or("");
        let spaced = code.replace('(', " ( ").replace(')', " ) ");
        out.extend(spaced.split_whitespace().map(String::from));
    }
    out
}

/// Shuffles tokens of real programs. Errors are expected; panics are not.
#[test]
fn damaged_source_is_rejected_calmly() {
    let words: Vec<Vec<String>> = SOURCES.iter().map(|s| tokens(s)).collect();
    let extra = ["9223372036854775807", "-9223372036854775808", "int64:x", "int[1..1]:y", "()", "%", "0", "\"a b\"", "\"", "slice", "type:str", "type:uint8[]"];
    let (compiled, slowest) = std::thread::scope(|s| {
        let jobs: Vec<_> = (1..=6u64)
            .map(|n| {
                let (words, extra) = (&words, &extra);
                s.spawn(move || {
                    let mut seed = n.wrapping_mul(0x9E37_79B9_7F4A_7C15);
                    let mut rnd = move |n: usize| {
                        seed ^= seed << 13;
                        seed ^= seed >> 7;
                        seed ^= seed << 17;
                        seed as usize % n
                    };
                    let (mut ok, mut slowest) = (0, (Duration::ZERO, String::new()));
                    for _ in 0..1500 {
                        let mut t = words[rnd(words.len())].clone();
                        for _ in 0..1 + rnd(3) {
                            let (i, j) = (rnd(t.len()), rnd(t.len()));
                            match rnd(5) {
                                0 => t.swap(i, j),
                                1 => t[i] = t[j].clone(),
                                2 => t[i] = extra[rnd(extra.len())].into(),
                                3 => drop(t.remove(i)),
                                _ => {
                                    let w = &words[rnd(words.len())];
                                    t[i] = w[rnd(w.len())].clone();
                                }
                            }
                        }
                        let src = t.join(" ");
                        let start = Instant::now();
                        ok += truelisp::compile(&src).is_ok() as u32;
                        if start.elapsed() > slowest.0 {
                            slowest = (start.elapsed(), src);
                        }
                    }
                    (ok, slowest)
                })
            })
            .collect();
        jobs.into_iter()
            .map(|j| j.join().unwrap())
            .fold((0, (Duration::ZERO, String::new())), |a, b| (a.0 + b.0, a.1.max(b.1)))
    });
    println!("{compiled} of 9000 still compiled; slowest took {:?}:\n{}", slowest.0, slowest.1);
    assert!(compiled > 100);
}

/// Sources written to waste the compiler's time. Each took from five seconds to
/// minutes before proofs shared a budget and inference went callees first.
#[test]
fn hostile_source_cannot_stall_the_host() {
    let ifs: String = (0..400)
        .map(|i| {
            format!(
                "(if (< (+ x {i}) (+ y z)) (set x (clamp:int32 (+ y (* {} z))))
                   (set y (clamp:int32 (- z x))))",
                i + 2
            )
        })
        .collect();
    let hard = format!(
        "(fn:f int32:a int32:b int32:c (let (int32:x a int32:y b int32:z c) {ifs} x))"
    );
    let chain: String = (0..1500).map(|i| format!("(fn:f{i} (f{}))", i + 1)).collect();
    // Each function passes its array on, so all of them change it in the end.
    let ring: String = (0..1500)
        .map(|i| format!("(fn:f{i} int8[1]:a (f{} a) (f{} a))", (i + 1) % 1500, (i + 7) % 1500))
        .collect();
    let ring = ring + "(fn:set-it int8[1]:a (set (at a 0) 1) (f0 a))";
    let mut nested = "(g a)".to_string();
    (0..90).for_each(|_| nested = format!("(+ (g a) {nested})"));
    let nested = format!("(fn:g int8[1]:a (wrap:int1 (at a 0))) (fn:f int8[1]:a {})", nested.repeat(150));
    // Text joined from thousands of pieces of unknown length.
    let text = format!("(fn:t uint8:n str:s (type:str{}))", " n s".repeat(8000));
    // Every write to one struct makes another one unknown, field by field.
    let fields: String = (0..2500).map(|i| format!(" int8:a{i}")).collect();
    let writes: String = (0..1200).map(|i| format!("(set (at:a{i} p) 1)")).collect();
    let structs = format!("(struct:s{fields}) (fn:f s:p s:q {writes})");
    for src in [hard.clone(), chain + "(fn:f1500 1)", ring, nested, text, structs] {
        let start = Instant::now();
        truelisp::compile(&src).unwrap();
        assert!(start.elapsed() < Duration::from_secs(20), "{:?}", start.elapsed());
    }
    // Once the budget is gone even an obvious claim fails, and the error says why.
    let copies: String = ["f", "g", "h", "i"].map(|n| hard.replace("fn:f", &format!("fn:{n}"))).concat();
    let e = truelisp::compile(&format!("{copies} (fn:last int8:a (prove (> (+ a 1) a)))")).unwrap_err();
    assert!(e.to_string().contains("budget"), "{e}");
}
