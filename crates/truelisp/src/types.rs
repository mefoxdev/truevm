use std::fmt;
use truevm::{Elem, Type};

pub const MIN: i128 = i64::MIN as i128;
pub const MAX: i128 = i64::MAX as i128;

/// A set of integers: everything in lo..=hi, minus zero when `nz` is set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Range {
    pub lo: i128,
    pub hi: i128,
    pub nz: bool,
}

impl Range {
    pub const FULL: Range = Range { lo: MIN, hi: MAX, nz: false };

    pub fn new(lo: i128, hi: i128) -> Range {
        Range { lo, hi, nz: false }
    }
    pub fn has_zero(self) -> bool {
        !self.nz && self.lo <= 0 && 0 <= self.hi
    }
    pub fn within(self, o: Range) -> bool {
        o.lo <= self.lo && self.hi <= o.hi && (o.has_zero() || !self.has_zero())
    }
    pub fn hull(self, o: Range) -> Range {
        Range {
            lo: self.lo.min(o.lo),
            hi: self.hi.max(o.hi),
            nz: !self.has_zero() && !o.has_zero(),
        }
    }
    /// Common values, or None when there are none.
    pub fn meet(self, o: Range) -> Option<Range> {
        Range { lo: self.lo.max(o.lo), hi: self.hi.min(o.hi), nz: self.nz || o.nz }.tidy()
    }
    /// Removes one value where the representation allows it.
    pub fn without(mut self, v: i128) -> Option<Range> {
        self.nz |= v == 0;
        self.lo += (self.lo == v) as i128;
        self.hi -= (self.hi == v) as i128;
        self.tidy()
    }
    fn tidy(mut self) -> Option<Range> {
        if self.nz {
            self.lo += (self.lo == 0) as i128;
            self.hi -= (self.hi == 0) as i128;
        }
        (self.lo <= self.hi).then_some(self)
    }

    fn corners(xs: &[i128], ys: &[i128], f: impl Fn(i128, i128) -> i128) -> Range {
        let mut all = xs.iter().flat_map(|&x| ys.iter().map(move |&y| (x, y))).map(|(x, y)| f(x, y));
        let first = all.next().unwrap_or(0);
        let (lo, hi) = all.fold((first, first), |(l, h), v| (l.min(v), h.max(v)));
        Range::new(lo, hi)
    }
    pub fn add(self, o: Range) -> Range {
        Range::new(self.lo + o.lo, self.hi + o.hi)
    }
    pub fn sub(self, o: Range) -> Range {
        Range::new(self.lo - o.hi, self.hi - o.lo)
    }
    pub fn mul(self, o: Range) -> Range {
        let mut r = Range::corners(&[self.lo, self.hi], &[o.lo, o.hi], |x, y| x * y);
        r.nz = !self.has_zero() && !o.has_zero();
        r
    }
    /// Truncating division. The caller has proved that `o` excludes zero.
    pub fn div(self, o: Range) -> Range {
        let ys: Vec<i128> =
            [o.lo, o.hi, -1, 1].into_iter().filter(|&y| y != 0 && o.lo <= y && y <= o.hi).collect();
        Range::corners(&[self.lo, self.hi], &ys, |x, y| x / y)
    }
    /// Remainder with the sign of the dividend.
    pub fn rem(self, o: Range) -> Range {
        let m = o.lo.abs().max(o.hi.abs()) - 1;
        Range::new(self.lo.max(-m).min(0), self.hi.min(m).max(0))
    }
    /// Moves bounds that grew since `old` out to the next intN bound.
    pub fn widen(mut self, old: Range) -> Range {
        let half = 1i128 << (self.bits() - 1);
        if self.lo < old.lo {
            self.lo = if self.lo < 0 { -half } else { 0 };
        }
        if self.hi > old.hi {
            self.hi = if self.hi < 0 { 0 } else { half - 1 };
        }
        self.nz &= !(self.lo == 0 || self.hi == 0);
        self
    }
    /// The narrowest intN that holds every value.
    pub fn bits(self) -> u32 {
        (1..127).find(|n| -(1i128 << (n - 1)) <= self.lo && self.hi < 1i128 << (n - 1)).unwrap_or(127)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ty {
    /// No value: the code does not return, or its type is not known yet.
    Never,
    Nil,
    Bool,
    Int(Range),
    /// `len` is None when it is not known until the program runs.
    Array { of: Elem, len: Option<u32> },
}

impl Ty {
    pub fn is_array(self) -> bool {
        matches!(self, Ty::Array { .. })
    }
    /// The type of an array's elements.
    pub fn elem(of: Elem) -> Ty {
        Ty::from_vm(of.into())
    }
    /// The type of an array with this many elements, if that is known.
    pub fn array(of: Elem, len: Option<i128>) -> Ty {
        Ty::Array { of, len: len.and_then(|n| u32::try_from(n).ok()).filter(|&n| n > 0) }
    }
    pub fn within(self, o: Ty) -> bool {
        match (self, o) {
            (Ty::Never, _) => true,
            (Ty::Int(a), Ty::Int(b)) => a.within(b),
            (Ty::Array { of: a, len: n }, Ty::Array { of: b, len: m }) => {
                Ty::elem(a).within(Ty::elem(b)) && (m.is_none() || n == m)
            }
            (a, b) => a == b,
        }
    }
    pub fn hull(self, o: Ty) -> Option<Ty> {
        match (self, o) {
            (Ty::Never, t) | (t, Ty::Never) => Some(t),
            (Ty::Int(a), Ty::Int(b)) => Some(Ty::Int(a.hull(b))),
            (Ty::Array { of: a, len: n }, Ty::Array { of: b, len: m }) => {
                let of = match (a, b) {
                    (Elem::Int { lo: a, hi: b }, Elem::Int { lo: c, hi: d }) => {
                        Elem::Int { lo: a.min(c), hi: b.max(d) }
                    }
                    _ => (a == b).then_some(a)?,
                };
                Some(Ty::Array { of, len: n.filter(|_| n == m) })
            }
            (a, b) => (a == b).then_some(a),
        }
    }
    pub fn vm(self) -> Type {
        match self {
            Ty::Never | Ty::Nil => Type::Nil,
            Ty::Bool => Type::Bool,
            Ty::Int(r) => Type::Int { lo: r.lo as i64, hi: r.hi as i64 },
            Ty::Array { of, len } => Type::Array { of, len },
        }
    }

    pub fn from_vm(t: Type) -> Ty {
        match t {
            Type::Nil => Ty::Nil,
            Type::Bool => Ty::Bool,
            Type::Int { lo, hi } => Ty::Int(Range::new(lo as i128, hi as i128)),
            Type::Array { of, len } => Ty::Array { of, len },
        }
    }

    pub fn parse(s: &str) -> Result<Ty, String> {
        s.parse().map(Ty::from_vm)
    }
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Ty::Never => write!(f, "never"),
            Ty::Int(r) => {
                let name = self.vm().to_string();
                match name.contains('[') {
                    true => write!(f, "int{} [{}..{}]", r.bits(), r.lo, r.hi)?,
                    false => write!(f, "{name}")?,
                }
                if r.nz && r.lo < 0 && r.hi > 0 {
                    write!(f, " except 0")?;
                }
                Ok(())
            }
            t => write!(f, "{}", t.vm()),
        }
    }
}
