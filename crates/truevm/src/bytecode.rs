use crate::record::{Count, Struct};
use std::fmt;
use std::str::FromStr;

macro_rules! codes {
    ($($name:ident),* $(,)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        #[repr(u8)]
        pub enum Code { $($name),* }
        impl Code {
            const ALL: &'static [Code] = &[$(Code::$name),*];
            pub fn from_u8(b: u8) -> Option<Code> { Self::ALL.get(b as usize).copied() }
        }
    };
}

// Operand meaning is documented (and enforced) in verify.rs.
codes!(
    LdI, LdK, Mov, Add, Sub, Mul, Div, Rem, AddI, Lt, Le, Eq, Ne, Jmp, Jz, Jnz, JLt, JLe, JEq,
    JNe, Back, ForLoop, WrapS, WrapU, Clamp, Check, Call, Host, Ret, Array, Fill, Load, Store, Len,
    Copy, Slice, Same, Pack, Join, Digits, Mark, Release, Keep,
    Get, Put, Inner, Text, SetText,
);

/// One instruction, 8 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Op {
    pub code: Code,
    pub a: u16,
    pub b: u16,
    pub c: u16,
}

impl Op {
    pub fn new(code: Code, a: u16, b: u16, c: u16) -> Op {
        Op { code, a, b, c }
    }
    pub fn ldi(dst: u16, v: i32) -> Op {
        Op::new(Code::LdI, dst, v as u16, (v >> 16) as u16)
    }
    #[inline(always)]
    pub fn imm32(self) -> i32 {
        (self.b as u32 | (self.c as u32) << 16) as i32
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Type {
    Nil,
    Bool,
    Int { lo: i64, hi: i64 },
    /// `len` is None when any length will do.
    Array { of: Elem, len: Option<u32> },
    /// `id` is the number of the struct in its signature.
    Struct { id: u16, count: Count },
}

/// What an array can hold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Elem {
    Bool,
    Int { lo: i64, hi: i64 },
}

impl Elem {
    /// The smallest and the largest value.
    pub(crate) fn range(self) -> (i64, i64) {
        match self {
            Elem::Bool => (0, 1),
            Elem::Int { lo, hi } => (lo, hi),
        }
    }
}

impl From<Elem> for Type {
    fn from(e: Elem) -> Type {
        match e {
            Elem::Bool => Type::Bool,
            Elem::Int { lo, hi } => Type::Int { lo, hi },
        }
    }
}

/// An array, or a part of one, as a register sees it. Elements are packed into
/// 8-byte slots of the register stack, 1, 2, 4, .. or 64 bits each, and never
/// cross a slot.
///
/// The register holds: bits 0..24 length, 24..27 log2 of the element's size in
/// bits, 27 set for signed elements, 28..64 the place of the first element: how
/// many elements of this size would fit below it. A constant with zero in place
/// of the last describes an array yet to be made. Registers are not trusted, so
/// every access checks both the length and the stack.
#[derive(Clone, Copy)]
pub struct ArrayRef(pub i64);

impl ArrayRef {
    pub const MAX_LEN: u32 = (1 << 24) - 1;
    /// More slots than this could not be told apart in an array of bools.
    pub(crate) const MAX_SLOTS: usize = 1 << 30;

    /// Describes `len` elements stored in the fewest bits that can hold them.
    pub fn layout(of: Elem, len: u32) -> ArrayRef {
        let (lo, hi) = of.range();
        let fits = |bits: u32| match lo < 0 {
            true => i64::MIN >> (64 - bits) <= lo && hi <= i64::MAX >> (64 - bits),
            false => bits == 64 || hi >> bits == 0,
        };
        let log = (0..6).find(|&log| fits(1 << log)).unwrap_or(6);
        ArrayRef(((lo < 0) as i64) << 27 | (log as i64) << 24 | (len & Self::MAX_LEN) as i64)
    }
    /// Whether this is something `layout` could have made.
    pub(crate) fn is_layout(self) -> bool {
        self.0 >> 28 == 0 && self.log() <= 6 && self.len() > 0
    }
    /// The described array, placed at a slot.
    pub fn at(self, slot: usize) -> ArrayRef {
        ArrayRef(self.0 & 0xFFF_FFFF | (slot as i64) << (6 - self.log().min(6)) << 28)
    }
    /// The same kind of elements in another number, not placed yet.
    pub(crate) fn resized(self, len: i64) -> Option<ArrayRef> {
        let fits = (0..=Self::MAX_LEN as i64).contains(&len);
        fits.then_some(ArrayRef(self.0 & 0xF00_0000 | len))
    }
    /// This array at the place of another one.
    pub(crate) fn moved(self, to: ArrayRef) -> ArrayRef {
        ArrayRef(self.0 & 0xFFF_FFFF | (to.place() << 28) as i64)
    }
    /// Elements `from..to`; None if they are not all there.
    pub(crate) fn slice(self, from: i64, to: i64) -> Option<ArrayRef> {
        let place = self.place().wrapping_add(from as u64);
        let part = self.0 & 0xF00_0000 | to.wrapping_sub(from) | (place << 28) as i64;
        (0 <= from && from <= to && to <= self.len()).then_some(ArrayRef(part))
    }
    #[inline(always)]
    pub(crate) fn len(self) -> i64 {
        self.0 & Self::MAX_LEN as i64
    }
    #[inline(always)]
    fn log(self) -> u32 {
        (self.0 >> 24) as u32 & 7
    }
    #[inline(always)]
    fn place(self) -> u64 {
        self.0 as u64 >> 28
    }
    pub(crate) fn first(self) -> usize {
        (self.place() << self.log() >> 6) as usize
    }
    /// The first slot after the last element.
    pub(crate) fn end(self) -> usize {
        ((self.place() + self.len() as u64) << self.log()).div_ceil(64) as usize
    }
    /// Compares the places of two arrays with elements of one size.
    pub(crate) fn is_before(self, o: ArrayRef) -> bool {
        self.place() < o.place()
    }
    /// A part of a struct: `field` says what lies there and how many slots from the
    /// beginning, `head` slots stand before it and belong to it.
    pub(crate) fn inner(self, field: ArrayRef, head: usize) -> Option<ArrayRef> {
        let end = field.first() + head + field.slots();
        (self.log() == 6 && end <= self.len() as usize)
            .then(|| field.at(self.first().wrapping_add(field.first() + head)))
    }
    /// The slots of whole numbers, if that is what this array holds.
    pub(crate) fn numbers(self, stack: &[i64]) -> Option<std::ops::Range<usize>> {
        let at = self.first()..self.first() + self.len() as usize;
        (self.log() == 6 && at.end <= stack.len()).then_some(at)
    }
    /// How many slots the elements take when the first one starts a slot.
    pub fn slots(self) -> usize {
        ((self.len() as usize) << self.log()).div_ceil(64)
    }
    /// The slots of the whole array, if the stack has them.
    /// `base` is where in the stack the slice begins.
    pub(crate) fn all(self, stack: &mut [i64], base: usize) -> Option<&mut [i64]> {
        let first = self.first().checked_sub(base)?;
        stack.get_mut(first..first + self.slots())
    }
    /// One slot filled with copies of `v`.
    pub fn pattern(self, v: i64) -> i64 {
        (self.log()..6).fold(v, |v, log| {
            let bits = 1 << log;
            let low = v & ((1 << bits) - 1);
            low | low << bits
        })
    }
    /// The slot of element `i`, its first bit there and the bits it lacks to 64.
    #[inline(always)]
    fn find(self, i: i64) -> (usize, u32, u32) {
        let bit = (self.place() + i as u64) << self.log();
        let spare = 64u32.wrapping_sub(1 << self.log());
        ((bit >> 6) as usize, bit as u32 & 63, spare & 63)
    }
    /// Element `i`; None if there is no such element.
    #[inline(always)]
    pub(crate) fn load(self, stack: &[i64], i: i64) -> Option<i64> {
        if i as u64 >= self.len() as u64 {
            return None;
        }
        let (slot, bit, spare) = self.find(i);
        let up = (stack.get(slot)? >> bit) << spare;
        Some(if self.0 & 1 << 27 != 0 { up >> spare } else { (up as u64 >> spare) as i64 })
    }
    /// `base` is where in the stack the slice begins.
    #[inline(always)]
    pub fn store(self, stack: &mut [i64], base: usize, i: i64, v: i64) -> Option<()> {
        if i as u64 >= self.len() as u64 {
            return None;
        }
        let (slot, bit, spare) = self.find(i);
        let mask = u64::MAX >> spare << bit;
        let place = stack.get_mut(slot.wrapping_sub(base))?;
        *place = (*place as u64 & !mask | (v as u64) << bit & mask) as i64;
        Some(())
    }
}

impl Type {
    #[inline]
    pub fn accepts(self, v: i64) -> bool {
        match self {
            Type::Nil => true,
            Type::Bool => v == 0 || v == 1,
            Type::Int { lo, hi } => lo <= v && v <= hi,
            // A number from outside is never a reference.
            Type::Array { .. } | Type::Struct { .. } => false,
        }
    }
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match *self {
            Type::Nil => write!(f, "nil"),
            Type::Bool => write!(f, "bool"),
            Type::Int { lo, hi } => {
                for n in 1..=64u32 {
                    let top = (1i128 << (n - 1)) - 1;
                    if (lo as i128, hi as i128) == (-top - 1, top) {
                        return write!(f, "int{n}");
                    }
                    if n < 64 && (lo as i128, hi as i128) == (0, (1i128 << n) - 1) {
                        return write!(f, "uint{n}");
                    }
                }
                write!(f, "int[{lo}..{hi}]")
            }
            Type::Array { of, len: Some(n) } => write!(f, "{}[{n}]", Type::from(of)),
            Type::Array { of, len: None } => write!(f, "{}[]", Type::from(of)),
            // Its name stands in the signature, see `Sig::type_name`.
            Type::Struct { id, count } => write!(f, "struct {id}{count}"),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sig {
    pub name: String,
    pub params: Vec<Type>,
    pub ret: Type,
    /// The structs that the types refer to.
    pub structs: Vec<Struct>,
}

impl Sig {
    pub fn type_name(&self, t: Type) -> String {
        match t {
            Type::Struct { id, count } => {
                format!("{}{count}", self.structs.get(id as usize).map_or("?", |s| &s.name))
            }
            t => t.to_string(),
        }
    }
}

impl FromStr for Type {
    type Err = String;

    /// Parses `bool`, `nil`, `intN`, `uintN`, `int[lo..hi]`, and arrays of them:
    /// `T[n]` or `T[]`. `str` is another name for `uint8[]`.
    fn from_str(s: &str) -> Result<Type, String> {
        let brackets = s.strip_suffix(']').and_then(|r| r.rsplit_once('['));
        if let Some((of, len)) = brackets.filter(|(_, n)| !n.contains("..")) {
            let of = match of.parse()? {
                Type::Bool => Elem::Bool,
                Type::Int { lo, hi } => Elem::Int { lo, hi },
                Type::Array { .. } | Type::Struct { .. } => return Err(format!("{s}: an array cannot hold arrays")),
                Type::Nil => return Err(format!("{s}: an array cannot hold nil")),
            };
            let max = ArrayRef::MAX_LEN;
            return match len.parse::<u32>() {
                _ if len.is_empty() => Ok(Type::Array { of, len: None }),
                Ok(n) if (1..=max).contains(&n) && !len.starts_with(['0', '+']) => {
                    Ok(Type::Array { of, len: Some(n) })
                }
                _ => Err(format!("{s}: the length must be a number between 1 and {max}")),
            };
        }
        let width = |digits: &str, max: u32| match digits.parse::<u32>() {
            Ok(n) if (1..=max).contains(&n) && !digits.starts_with(['0', '+']) => Ok(n),
            _ => Err(format!("{s}: width must be between 1 and {max}")),
        };
        if s == "str" {
            Ok(Type::Array { of: Elem::Int { lo: 0, hi: 255 }, len: None })
        } else if s == "bool" {
            Ok(Type::Bool)
        } else if s == "nil" {
            Ok(Type::Nil)
        } else if s == "int" || s == "uint" {
            Err(format!("{s} needs a size, for example {s}12 or int[0..100]"))
        } else if let Some(r) = s.strip_prefix("int[").and_then(|r| r.strip_suffix(']')) {
            let bounds = r.split_once("..").and_then(|(a, b)| Some((a.parse().ok()?, b.parse().ok()?)));
            match bounds {
                Some((lo, hi)) if lo <= hi => Ok(Type::Int { lo, hi }),
                Some(_) => Err(format!("{s} is empty")),
                None => Err(format!("{s}: expected int[lo..hi] with int64 bounds")),
            }
        } else if let Some(d) = s.strip_prefix("uint") {
            Ok(Type::Int { lo: 0, hi: i64::MAX >> (63 - width(d, 63)?) })
        } else if let Some(d) = s.strip_prefix("int") {
            let shift = 64 - width(d, 64)?;
            Ok(Type::Int { lo: i64::MIN >> shift, hi: i64::MAX >> shift })
        } else {
            Err(format!("unknown type {s}"))
        }
    }
}

/// `type:name type type ..`, for example `uint8:health int16`.
impl fmt::Display for Sig {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}:{}", self.type_name(self.ret), self.name)?;
        self.params.iter().try_for_each(|&t| write!(f, " {}", self.type_name(t)))?;
        self.structs.iter().try_for_each(|s| write!(f, " {s}"))
    }
}

impl FromStr for Sig {
    type Err = String;

    /// Reads what `extern` takes in the language: `uint8:health int16:id`.
    /// Parameter names are optional. If a type is a struct, its declaration follows:
    /// `nil:save player:p (struct:player str[..16]:name uint16:coins)`.
    fn from_str(s: &str) -> Result<Sig, String> {
        let from = s.find("(struct:").unwrap_or(s.len());
        let declared = s[from..].split_inclusive(')').filter(|d| !d.trim().is_empty());
        let structs = declared.map(Struct::parse).collect::<Result<Vec<_>, _>>()?;
        let parse = |t: &str| {
            let (name, count) = t.split_once('[').map_or((t, None), |(n, c)| (n, c.strip_suffix(']')));
            let Some(id) = structs.iter().position(|s| s.name == name) else { return t.parse() };
            let count = match count {
                None => Count::One,
                Some("") => Count::Any,
                Some(n) => Count::Exactly(n.parse().map_err(|_| format!("{t}: the length must be a number"))?),
            };
            Ok(Type::Struct { id: id as u16, count })
        };
        let mut words = s[..from].split_whitespace();
        let head = words.next().unwrap_or("");
        let (ret, name) = match head.rsplit_once(':') {
            Some((ret, name)) if !name.is_empty() => (parse(ret)?, name.to_string()),
            _ => return Err(format!("expected type:name type:arg .., found {s:?}")),
        };
        let param = |w: &str| match parse(w.split(':').next().unwrap_or(w))? {
            Type::Nil => Err("a parameter cannot have type nil".to_string()),
            t => Ok(t),
        };
        if let Type::Array { .. } | Type::Struct { .. } = ret {
            return Err(NO_HOST_RETURN.to_string());
        }
        let mut sig = Sig { name, params: words.map(param).collect::<Result<_, _>>()?, ret, structs: vec![] };
        // Numbered in the order they are used, whatever the order of the text.
        let mut order = Vec::new();
        for t in &mut sig.params {
            if let Type::Struct { id, .. } = t {
                let i = order.iter().position(|o| o == id).unwrap_or(order.len());
                if i == order.len() {
                    order.push(*id);
                }
                *id = i as u16;
            }
        }
        sig.structs = order.into_iter().map(|id| structs[id as usize].clone()).collect();
        Ok(sig)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Func {
    pub sig: Sig,
    pub nregs: u16,
    /// A function with the same parameters that must return true before the
    /// host may call this one.
    pub guard: Option<u16>,
    pub code: Vec<Op>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Module {
    pub consts: Vec<i64>,
    /// Slots that lie at the bottom of the stack and never change: the elements of
    /// constant arrays. A reference to one is an ordinary constant.
    pub data: Vec<i64>,
    pub ranges: Vec<(i64, i64)>,
    pub hosts: Vec<Sig>,
    pub funcs: Vec<Func>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecodeError(pub &'static str);

impl fmt::Display for DecodeError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "bad module: {}", self.0)
    }
}

/// The host reads the script's arrays and has nowhere to put its own.
pub(crate) const NO_HOST_RETURN: &str = "a host function cannot return an array";

const MAGIC: &[u8; 4] = b"TVM3";
const NO_GUARD: u16 = u16::MAX;

impl Module {
    pub fn encode(&self) -> Vec<u8> {
        fn n(o: &mut Vec<u8>, v: usize) {
            o.extend((v as u32).to_le_bytes())
        }
        fn ty(o: &mut Vec<u8>, t: Type) {
            match t {
                Type::Nil => o.push(0),
                Type::Bool => o.push(1),
                Type::Int { lo, hi } => {
                    o.push(2);
                    o.extend(lo.to_le_bytes());
                    o.extend(hi.to_le_bytes());
                }
                Type::Array { of, len } => {
                    o.push(3);
                    ty(o, of.into());
                    n(o, len.unwrap_or(0) as usize);
                }
                Type::Struct { id, count } => {
                    o.push(4);
                    n(o, id as usize);
                    n(o, match count { Count::Any => 0, Count::One => u32::MAX as usize, Count::Exactly(len) => len as usize });
                }
            }
        }
        fn sig(o: &mut Vec<u8>, s: &Sig) {
            n(o, s.name.len());
            o.extend(s.name.as_bytes());
            n(o, s.params.len());
            s.params.iter().for_each(|&t| ty(o, t));
            ty(o, s.ret);
            // As text: a declaration is short, and there is one way to read it.
            let structs: String = s.structs.iter().map(Struct::to_string).collect();
            n(o, structs.len());
            o.extend(structs.as_bytes());
        }
        let o = &mut MAGIC.to_vec();
        n(o, self.consts.len());
        self.consts.iter().for_each(|c| o.extend(c.to_le_bytes()));
        n(o, self.data.len());
        self.data.iter().for_each(|c| o.extend(c.to_le_bytes()));
        n(o, self.ranges.len());
        for (lo, hi) in &self.ranges {
            o.extend(lo.to_le_bytes());
            o.extend(hi.to_le_bytes());
        }
        n(o, self.hosts.len());
        self.hosts.iter().for_each(|s| sig(o, s));
        n(o, self.funcs.len());
        for f in &self.funcs {
            sig(o, &f.sig);
            o.extend(f.nregs.to_le_bytes());
            o.extend(f.guard.unwrap_or(NO_GUARD).to_le_bytes());
            n(o, f.code.len());
            for op in &f.code {
                o.push(op.code as u8);
                for x in [op.a, op.b, op.c] {
                    o.extend(x.to_le_bytes());
                }
            }
        }
        std::mem::take(o)
    }

    /// Decodes untrusted bytes. Never panics; memory use is proportional to
    /// the input because every element consumes at least one byte.
    pub fn decode(bytes: &[u8]) -> Result<Module, DecodeError> {
        let mut r = Reader(bytes);
        if &r.take::<4>()? != MAGIC {
            return Err(DecodeError("wrong magic or version"));
        }
        let mut m = Module::default();
        for _ in 0..r.n()? {
            m.consts.push(r.i64()?);
        }
        for _ in 0..r.n()? {
            m.data.push(r.i64()?);
        }
        for _ in 0..r.n()? {
            m.ranges.push((r.i64()?, r.i64()?));
        }
        for _ in 0..r.n()? {
            m.hosts.push(r.sig()?);
        }
        for _ in 0..r.n()? {
            let sig = r.sig()?;
            let nregs = r.u16()?;
            let guard = Some(r.u16()?).filter(|g| *g != NO_GUARD);
            let mut code = Vec::new();
            for _ in 0..r.n()? {
                let c = Code::from_u8(r.take::<1>()?[0]).ok_or(DecodeError("unknown opcode"))?;
                code.push(Op::new(c, r.u16()?, r.u16()?, r.u16()?));
            }
            m.funcs.push(Func { sig, nregs, guard, code });
        }
        if !r.0.is_empty() {
            return Err(DecodeError("trailing bytes"));
        }
        Ok(m)
    }
}

struct Reader<'a>(&'a [u8]);

impl Reader<'_> {
    fn take<const N: usize>(&mut self) -> Result<[u8; N], DecodeError> {
        let (head, rest) = self.0.split_first_chunk::<N>().ok_or(DecodeError("truncated"))?;
        self.0 = rest;
        Ok(*head)
    }
    fn u16(&mut self) -> Result<u16, DecodeError> {
        self.take().map(u16::from_le_bytes)
    }
    fn n(&mut self) -> Result<u32, DecodeError> {
        self.take().map(u32::from_le_bytes)
    }
    fn i64(&mut self) -> Result<i64, DecodeError> {
        self.take().map(i64::from_le_bytes)
    }
    fn ty(&mut self) -> Result<Type, DecodeError> {
        match self.take::<1>()?[0] {
            0 => Ok(Type::Nil),
            1 => Ok(Type::Bool),
            2 => Ok(Type::Int { lo: self.i64()?, hi: self.i64()? }),
            3 => {
                let of = match self.take::<1>()?[0] {
                    1 => Elem::Bool,
                    2 => Elem::Int { lo: self.i64()?, hi: self.i64()? },
                    _ => return Err(DecodeError("unknown element type")),
                };
                let len = Some(self.n()?).filter(|n| *n != 0);
                Ok(Type::Array { of, len })
            }
            4 => {
                let id = u16::try_from(self.n()?).map_err(|_| DecodeError("unknown struct"))?;
                let count = match self.n()? { 0 => Count::Any, u32::MAX => Count::One, n => Count::Exactly(n) };
                Ok(Type::Struct { id, count })
            }
            _ => Err(DecodeError("unknown type")),
        }
    }
    fn text(&mut self) -> Result<&str, DecodeError> {
        let len = self.n()? as usize;
        if len > self.0.len() {
            return Err(DecodeError("truncated"));
        }
        let (name, rest) = self.0.split_at(len);
        self.0 = rest;
        std::str::from_utf8(name).map_err(|_| DecodeError("name is not UTF-8"))
    }
    fn sig(&mut self) -> Result<Sig, DecodeError> {
        let name = self.text()?.to_string();
        let mut params = Vec::new();
        for _ in 0..self.n()? {
            params.push(self.ty()?);
        }
        let ret = self.ty()?;
        let structs = self.text()?.split_inclusive(')').map(Struct::parse).collect::<Result<_, _>>();
        Ok(Sig { name, params, ret, structs: structs.map_err(|_| DecodeError("damaged struct"))? })
    }
}
