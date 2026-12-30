//! Structs: how one lies in 8-byte slots, for the VM and for hosts.
//!
//! A number or a bool takes one slot. Text takes a slot for its length and room for
//! the longest text allowed, with zeros after the end. An array takes the slots its
//! packed elements need. So a struct is an array of int64 for everything in the VM
//! that moves memory around, and a plain C struct for a host.

use crate::bytecode::{ArrayRef, Elem, Type};
use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Field {
    One(Elem),
    Array(Elem, u32),
    /// `str[..n]`: at most n bytes.
    Text(u32),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Struct {
    pub name: String,
    pub fields: Vec<(String, Field)>,
}

/// How many structs a value holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Count {
    One,
    Exactly(u32),
    Any,
}

/// The value of a field outside of the VM.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    Number(i64),
    Bool(bool),
    Text(Vec<u8>),
    Array(Vec<i64>),
}

pub(crate) const BYTE: Elem = Elem::Int { lo: 0, hi: 255 };
pub(crate) const SLOT: Elem = Elem::Int { lo: i64::MIN, hi: i64::MAX };

impl Field {
    pub fn slots(self) -> usize {
        match self {
            Field::One(_) => 1,
            Field::Array(of, n) => ArrayRef::layout(of, n).slots(),
            Field::Text(most) => 1 + ArrayRef::layout(BYTE, most).slots(),
        }
    }
}

impl Struct {
    /// More slots than this no struct may have.
    pub const MAX_SLOTS: usize = 1 << 16;

    pub fn slots(&self) -> usize {
        self.fields.iter().map(|(_, f)| f.slots()).sum()
    }
    /// The first slot of field `i`.
    pub fn place(&self, i: usize) -> usize {
        self.fields[..i].iter().map(|(_, f)| f.slots()).sum()
    }

    /// Checks every field of one struct. If something does not fit its type,
    /// returns that value. Bytes after the end of a text and
    /// bits after the last element of an array become zero, so equal structs have
    /// equal slots.
    pub(crate) fn check(&self, slots: &mut [i64]) -> Result<(), i64> {
        let mut rest = slots;
        for (_, f) in &self.fields {
            let (mine, after) = rest.split_at_mut(f.slots());
            rest = after;
            let fits = |of: Elem, v: i64| if (of.range().0..=of.range().1).contains(&v) { Ok(()) } else { Err(v) };
            match *f {
                Field::One(of) => fits(of, mine[0])?,
                Field::Array(of, n) => {
                    let a = ArrayRef::layout(of, n);
                    (0..n as i64).try_for_each(|i| fits(of, a.load(mine, i).unwrap_or(0)))?;
                    let clean: Vec<i64> = (0..n as i64).map(|i| a.load(mine, i).unwrap_or(0)).collect();
                    mine.fill(0);
                    for (i, v) in clean.into_iter().enumerate() {
                        a.store(mine, 0, i as i64, v);
                    }
                }
                Field::Text(most) => {
                    fits(Elem::Int { lo: 0, hi: most as i64 }, mine[0])?;
                    let a = ArrayRef::layout(BYTE, (mine.len() as u32 - 1) * 8);
                    for i in mine[0]..a.len() {
                        a.store(&mut mine[1..], 0, i, 0);
                    }
                }
            }
        }
        Ok(())
    }

    /// Turns one struct into slots. Says what is wrong if it does not fit.
    pub fn pack(&self, items: &[Item]) -> Result<Vec<i64>, String> {
        if items.len() != self.fields.len() {
            return Err(format!("{} has {} fields, but {} are given", self.name, self.fields.len(), items.len()));
        }
        let mut out = Vec::with_capacity(self.slots());
        for ((name, f), item) in self.fields.iter().zip(items) {
            let bad = || format!("{}:{name} must be {f}", self.name);
            let from = out.len();
            match (f, item) {
                (Field::One(Elem::Bool), Item::Bool(b)) => out.push(*b as i64),
                (Field::One(Elem::Int { .. }), Item::Number(n)) => out.push(*n),
                (Field::Text(most), Item::Text(t)) if t.len() <= *most as usize => {
                    out.push(t.len() as i64);
                    out.resize(from + f.slots(), 0);
                    let a = ArrayRef::layout(BYTE, t.len() as u32);
                    for (i, &b) in t.iter().enumerate() {
                        a.store(&mut out[from + 1..], 0, i as i64, b as i64);
                    }
                }
                (Field::Array(of, n), Item::Array(a)) if a.len() == *n as usize && a.iter().all(|v| (of.range().0..=of.range().1).contains(v)) => {
                    out.resize(from + f.slots(), 0);
                    let to = ArrayRef::layout(*of, *n);
                    for (i, &v) in a.iter().enumerate() {
                        to.store(&mut out[from..], 0, i as i64, v);
                    }
                }
                _ => return Err(bad()),
            }
        }
        match self.check(&mut out.clone()) {
            Ok(()) => Ok(out),
            Err(v) => Err(format!("{v} does not fit a field of {}", self.name)),
        }
    }

    /// The opposite, for slots that came out of the VM.
    pub fn unpack(&self, slots: &[i64]) -> Vec<Item> {
        let mut rest = slots;
        let take = |(_, f): &(String, Field)| {
            let (mine, after) = rest.split_at(f.slots().min(rest.len()));
            rest = after;
            let all = |a: ArrayRef, at: usize| (0..a.len()).map(|i| a.load(&mine[at..], i).unwrap_or(0)).collect::<Vec<_>>();
            match *f {
                Field::One(Elem::Bool) => Item::Bool(mine[0] == 1),
                Field::One(_) => Item::Number(mine[0]),
                Field::Array(of, n) => Item::Array(all(ArrayRef::layout(of, n), 0)),
                Field::Text(most) => {
                    let n = mine[0].clamp(0, most as i64) as u32;
                    Item::Text(all(ArrayRef::layout(BYTE, n), 1).into_iter().map(|v| v as u8).collect())
                }
            }
        };
        self.fields.iter().map(take).collect()
    }

    /// The way the script would write it: `(type:player "Fox" 100 0)`.
    pub fn show(&self, slots: &[i64]) -> String {
        let mut out = format!("(type:{}", self.name);
        for item in self.unpack(slots) {
            out += &match item {
                Item::Number(n) => format!(" {n}"),
                Item::Bool(b) => format!(" {b}"),
                Item::Text(t) => format!(" {:?}", String::from_utf8_lossy(&t)),
                Item::Array(a) => format!(" {a:?}"),
            };
        }
        out + ")"
    }

    /// Reads `(struct:name type:field ..)`.
    pub fn parse(text: &str) -> Result<Struct, String> {
        let inner = text.trim().strip_prefix("(struct:").and_then(|t| t.strip_suffix(')'));
        let mut words = inner.ok_or(format!("expected (struct:name type:field ..), found {text:?}"))?.split_whitespace();
        let name = words.next().unwrap_or("").to_string();
        let field = |w: &str| match w.rsplit_once(':') {
            Some((t, field)) => Ok((field.to_string(), t.parse()?)),
            None => Err(format!("expected type:field, found {w:?}")),
        };
        Ok(Struct { name, fields: words.map(field).collect::<Result<_, String>>()? })
    }
}

impl std::str::FromStr for Field {
    type Err = String;

    fn from_str(s: &str) -> Result<Field, String> {
        if let Some((of, most)) = s.strip_suffix(']').and_then(|s| s.split_once("[..")) {
            return match most.parse::<u32>() {
                Ok(n) if matches!(of, "str" | "uint8") && (1..=400_000).contains(&n) && !most.starts_with(['0', '+']) => Ok(Field::Text(n)),
                _ => Err(format!("{s}: expected str[..n], where n is from 1 to 400000")),
            };
        }
        match s.parse::<Type>()? {
            Type::Bool => Ok(Field::One(Elem::Bool)),
            Type::Int { lo, hi } => Ok(Field::One(Elem::Int { lo, hi })),
            Type::Array { of, len: Some(n) } => Ok(Field::Array(of, n)),
            Type::Array { of: BYTE, len: None } => Err(format!("{s}: a text inside a struct needs a limit, for example str[..16]")),
            _ => Err(format!("{s} cannot be the type of a field")),
        }
    }
}

impl fmt::Display for Field {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match *self {
            Field::One(of) => Type::from(of).fmt(f),
            Field::Array(of, n) => Type::Array { of, len: Some(n) }.fmt(f),
            Field::Text(n) => write!(f, "str[..{n}]"),
        }
    }
}

impl fmt::Display for Struct {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "(struct:{}", self.name)?;
        self.fields.iter().try_for_each(|(name, t)| write!(f, " {t}:{name}"))?;
        write!(f, ")")
    }
}

impl fmt::Display for Count {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Count::One => Ok(()),
            Count::Exactly(n) => write!(f, "[{n}]"),
            Count::Any => write!(f, "[]"),
        }
    }
}
