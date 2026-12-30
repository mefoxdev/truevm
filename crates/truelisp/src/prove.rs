//! A small prover for linear integer arithmetic with and/or/not.
//!
//! To prove a goal it looks for a contradiction between the known facts and
//! the goal's negation: disjunctions are split into cases, and each case is
//! refuted by Fourier-Motzkin elimination with integer rounding. It may give
//! up on true goals (size limits, products of unknowns) but every shortcut
//! drops facts, so it never proves a false one.

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};

pub type Sym = u32;

/// Work the prover may still do, in units of roughly one touched term. One
/// budget serves a whole compilation, so hostile source cannot stall a host.
/// Counting work instead of time keeps results the same on every machine.
pub struct Budget(Cell<u64>);

impl Budget {
    pub fn new(work: u64) -> Budget {
        Budget(Cell::new(work))
    }
    pub fn empty(&self) -> bool {
        self.0.get() == 0
    }
    /// Returns false once the budget is gone.
    pub fn spend(&self, work: usize) -> bool {
        self.0.set(self.0.get().saturating_sub(work as u64));
        !self.empty()
    }
}

/// c + sum of coefficient * symbol.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Lin {
    terms: BTreeMap<Sym, i128>,
    c: i128,
}

impl Lin {
    pub fn num(c: i128) -> Lin {
        Lin { terms: BTreeMap::new(), c }
    }
    pub fn sym(s: Sym) -> Lin {
        Lin { terms: BTreeMap::from([(s, 1)]), c: 0 }
    }
    pub fn constant(&self) -> Option<i128> {
        self.terms.is_empty().then_some(self.c)
    }
    /// self * j + o * k, or None on overflow.
    fn mix(&self, j: i128, o: &Lin, k: i128) -> Option<Lin> {
        let mut out = Lin::num(self.c.checked_mul(j)?.checked_add(o.c.checked_mul(k)?)?);
        for (&s, &a) in &self.terms {
            out.terms.insert(s, a.checked_mul(j)?);
        }
        for (&s, &b) in &o.terms {
            let e = out.terms.entry(s).or_insert(0);
            *e = e.checked_add(b.checked_mul(k)?)?;
        }
        out.terms.retain(|_, a| *a != 0);
        Some(out)
    }
    /// self + o * k. None if the numbers get too big to keep exact.
    pub fn plus(&self, o: &Lin, k: i128) -> Option<Lin> {
        const BIG: u128 = 1 << 80;
        self.mix(1, o, k)
            .filter(|l| l.c.unsigned_abs() < BIG && l.terms.values().all(|a| a.unsigned_abs() < BIG))
    }
    /// self - o + c, for operands that came out of `plus`.
    fn minus(&self, o: &Lin, c: i128) -> Lin {
        let mut l = self.mix(1, o, -1).expect("terms are kept below 2^80");
        l.c += c;
        l
    }
    fn gcd(&self) -> i128 {
        self.terms.values().fold(0, |mut a, &b| {
            let mut b = b.abs();
            while b != 0 {
                (a, b) = (b, a % b);
            }
            a
        })
    }
}

#[derive(Clone, Debug)]
pub enum Fact {
    /// The expression is >= 0.
    Ge(Lin),
    /// The expression is 0.
    Zero(Lin),
    And(Vec<Fact>),
    Or(Vec<Fact>),
    /// A fact that only says what a new symbol means. It is ignored unless
    /// that symbol matters, which saves a lot of case splitting.
    Define(Sym, Box<Fact>),
}

impl Fact {
    pub fn le(a: &Lin, b: &Lin) -> Fact {
        Fact::Ge(b.minus(a, 0))
    }
    pub fn lt(a: &Lin, b: &Lin) -> Fact {
        Fact::Ge(b.minus(a, -1))
    }
    pub fn eq(a: &Lin, b: &Lin) -> Fact {
        Fact::Zero(a.minus(b, 0))
    }
    pub fn not(&self) -> Fact {
        let zero = Lin::num(0);
        match self {
            Fact::Ge(l) => Fact::lt(l, &zero),
            Fact::Zero(l) => Fact::Or(vec![Fact::lt(l, &zero), Fact::lt(&zero, l)]),
            Fact::And(fs) => Fact::Or(fs.iter().map(Fact::not).collect()),
            Fact::Or(fs) => Fact::And(fs.iter().map(Fact::not).collect()),
            Fact::Define(_, f) => f.not(),
        }
    }
    /// Number of terms, the measure of how much work a fact is.
    fn size(&self) -> usize {
        match self {
            Fact::Ge(l) | Fact::Zero(l) => 1 + l.terms.len(),
            Fact::And(fs) | Fact::Or(fs) => 1 + fs.iter().map(Fact::size).sum::<usize>(),
            Fact::Define(_, f) => f.size(),
        }
    }
    fn symbols(&self, out: &mut BTreeSet<Sym>) {
        match self {
            Fact::Ge(l) | Fact::Zero(l) => out.extend(l.terms.keys()),
            Fact::And(fs) | Fact::Or(fs) => fs.iter().for_each(|f| f.symbols(out)),
            Fact::Define(_, f) => f.symbols(out),
        }
    }
}

/// Tries to show that `goal` follows from `facts`. `effort` bounds the number
/// of cases examined for this goal alone.
pub fn prove(facts: &[Fact], goal: &Fact, effort: u32, budget: &Budget) -> bool {
    if budget.empty() || !budget.spend(facts.iter().map(Fact::size).sum()) {
        return false;
    }
    // Only facts connected to the goal through shared symbols can matter.
    let mut known = BTreeSet::new();
    goal.symbols(&mut known);
    let mut rest: Vec<(&Fact, BTreeSet<Sym>)> = facts
        .iter()
        .map(|f| {
            let mut s = BTreeSet::new();
            f.symbols(&mut s);
            (f, s)
        })
        .collect();
    let mut used = Vec::new();
    loop {
        let before = rest.len();
        rest.retain(|(f, s)| {
            let hit = match f {
                Fact::Define(s, _) => known.contains(s),
                _ => !s.is_disjoint(&known),
            };
            if hit {
                known.extend(s);
                used.push(*f);
            }
            !hit
        });
        if rest.len() == before {
            break;
        }
    }
    let mut case = Case::default();
    used.into_iter().for_each(|f| case.add(f));
    case.add(&goal.not());
    case.refute(&mut { effort }, budget)
}

/// True if the facts contradict each other.
pub fn impossible(facts: &[Fact], effort: u32, budget: &Budget) -> bool {
    let mut case = Case::default();
    facts.iter().for_each(|f| case.add(f));
    case.refute(&mut { effort }, budget)
}

#[derive(Clone, Default)]
struct Case {
    ge: Vec<Lin>,
    zero: Vec<Lin>,
    splits: Vec<Vec<Fact>>,
    closed: bool,
}

impl Case {
    fn add(&mut self, f: &Fact) {
        match f {
            Fact::Ge(l) => self.ge.push(l.clone()),
            Fact::Zero(l) => self.zero.push(l.clone()),
            Fact::And(fs) => fs.iter().for_each(|f| self.add(f)),
            Fact::Or(fs) => match &fs[..] {
                [] => self.closed = true,
                [f] => self.add(f),
                _ => self.splits.push(fs.clone()),
            },
            Fact::Define(_, f) => self.add(f),
        }
    }

    fn refute(mut self, effort: &mut u32, budget: &Budget) -> bool {
        if self.closed {
            return true;
        }
        if *effort == 0 {
            return false;
        }
        *effort -= 1;
        // Each case below starts with a copy of this one.
        let size = self.ge.len() + self.zero.len();
        let splits: usize = self.splits.iter().flatten().map(Fact::size).sum();
        if !budget.spend(size + splits) {
            return false;
        }
        if infeasible(self.ge.clone(), self.zero.clone(), budget) {
            return true;
        }
        // Latest first: the goal, then the facts nearest to it.
        let Some(options) = self.splits.pop() else { return false };
        options.iter().all(|f| {
            let mut c = self.clone();
            c.add(f);
            c.refute(effort, budget)
        })
    }
}

/// True only if no integers satisfy every constraint.
fn infeasible(mut ge: Vec<Lin>, mut zero: Vec<Lin>, budget: &Budget) -> bool {
    while let Some(mut z) = zero.pop() {
        let g = z.gcd();
        if g == 0 {
            if z.c != 0 {
                return true;
            }
            continue;
        }
        if z.c % g != 0 {
            return true;
        }
        z.terms.values_mut().for_each(|a| *a /= g);
        z.c /= g;
        let Some((&s, &a)) = z.terms.iter().find(|(_, a)| a.abs() == 1) else {
            ge.extend(z.mix(-1, &Lin::num(0), 0));
            ge.push(z);
            continue;
        };
        if !budget.spend((ge.len() + zero.len()) * (1 + z.terms.len())) {
            return false;
        }
        // Cancel s everywhere by adding a multiple of the equation.
        let cancel = |l: Lin| match l.terms.get(&s) {
            Some(&b) => b.checked_mul(-a).and_then(|k| l.mix(1, &z, k)),
            None => Some(l),
        };
        zero = zero.into_iter().filter_map(cancel).collect();
        ge = ge.into_iter().filter_map(cancel).collect();
    }

    const MAX_CONSTRAINTS: usize = 400;
    // For equal coefficients only the smallest constant matters.
    let mut all: BTreeMap<BTreeMap<Sym, i128>, i128> = BTreeMap::new();
    let mut fresh = ge;
    loop {
        for mut l in fresh.drain(..) {
            let g = l.gcd();
            if g == 0 {
                if l.c < 0 {
                    return true;
                }
                continue;
            }
            l.terms.values_mut().for_each(|a| *a /= g);
            let c = l.c.div_euclid(g);
            all.entry(l.terms).and_modify(|old| *old = c.min(*old)).or_insert(c);
        }
        let mut uses: BTreeMap<Sym, (usize, usize)> = BTreeMap::new();
        for (&s, &a) in all.keys().flatten() {
            let u = uses.entry(s).or_default();
            if a > 0 { u.0 += 1 } else { u.1 += 1 }
        }
        let Some((&s, &(p, n))) = uses.iter().min_by_key(|(_, (p, n))| p * n) else {
            return false;
        };
        let terms = all.keys().map(BTreeMap::len).sum::<usize>();
        if all.len() + p * n > MAX_CONSTRAINTS || !budget.spend(terms + p * n * uses.len()) {
            return false;
        }
        let (mut lower, mut upper) = (Vec::new(), Vec::new());
        all.retain(|terms, c| {
            let Some(&a) = terms.get(&s) else { return true };
            let l = Lin { terms: terms.clone(), c: *c };
            if a > 0 { lower.push((a, l)) } else { upper.push((-a, l)) }
            false
        });
        for (a, l) in &lower {
            fresh.extend(upper.iter().filter_map(|(b, u)| l.mix(*b, u, *a)));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Compares the prover with brute force on random small systems. Every
    /// symbol is bounded, so brute force is exact.
    #[test]
    fn never_proves_a_false_goal() {
        let mut seed = 88172645463325252u64;
        let mut rnd = move |n: i128| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed % n as u64) as i128
        };
        fn holds(f: &Fact, v: &[i128]) -> bool {
            let val = |l: &Lin| l.c + l.terms.iter().map(|(s, a)| a * v[*s as usize]).sum::<i128>();
            match f {
                Fact::Ge(l) => val(l) >= 0,
                Fact::Zero(l) => val(l) == 0,
                Fact::And(fs) => fs.iter().all(|f| holds(f, v)),
                Fact::Or(fs) => fs.iter().any(|f| holds(f, v)),
                Fact::Define(_, f) => holds(f, v),
            }
        }
        let (mut proved, mut missed) = (0, 0);
        for _ in 0..20_000 {
            let mut atom = || {
                let terms = (0..3).map(|s| (s, rnd(7) - 3)).filter(|(_, a)| *a != 0).collect();
                let l = Lin { terms, c: rnd(13) - 6 };
                if rnd(4) == 0 { Fact::Zero(l) } else { Fact::Ge(l) }
            };
            let mut facts = vec![atom(), Fact::Or(vec![atom(), Fact::And(vec![atom(), atom()])])];
            let goal = Fact::Or(vec![atom(), atom().not()]);
            for s in 0..3 {
                facts.push(Fact::le(&Lin::num(-3), &Lin::sym(s)));
                facts.push(Fact::le(&Lin::sym(s), &Lin::num(3)));
            }
            let truth = (0..343).all(|i| {
                let v = [i % 7 - 3, i / 7 % 7 - 3, i / 49 - 3];
                !facts.iter().all(|f| holds(f, &v)) || holds(&goal, &v)
            });
            let answer = prove(&facts, &goal, 1000, &Budget::new(u64::MAX));
            assert!(truth || !answer, "{facts:?} does not imply {goal:?}");
            proved += answer as u32;
            missed += (truth && !answer) as u32;
        }
        assert!(proved > 1000 && missed * 10 < proved, "proved {proved}, missed {missed}");
    }
}
