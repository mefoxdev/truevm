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
    JNe, Back, ForLoop, WrapS, WrapU, Clamp, Check, Call, Host, Ret,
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
}

impl Type {
    #[inline]
    pub fn accepts(self, v: i64) -> bool {
        match self {
            Type::Nil => true,
            Type::Bool => v == 0 || v == 1,
            Type::Int { lo, hi } => lo <= v && v <= hi,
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
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sig {
    pub name: String,
    pub params: Vec<Type>,
    pub ret: Type,
}

impl FromStr for Type {
    type Err = String;

    /// Parses `bool`, `nil`, `intN`, `uintN` or `int[lo..hi]`.
    fn from_str(s: &str) -> Result<Type, String> {
        let width = |digits: &str, max: u32| match digits.parse::<u32>() {
            Ok(n) if (1..=max).contains(&n) && !digits.starts_with(['0', '+']) => Ok(n),
            _ => Err(format!("{s}: width must be between 1 and {max}")),
        };
        if s == "bool" {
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
        write!(f, "{}:{}", self.ret, self.name)?;
        self.params.iter().try_for_each(|t| write!(f, " {t}"))
    }
}

impl FromStr for Sig {
    type Err = String;

    /// Reads what `extern` takes in the language: `uint8:health int16:id`.
    /// Parameter names are optional.
    fn from_str(s: &str) -> Result<Sig, String> {
        let mut words = s.split_whitespace();
        let head = words.next().unwrap_or("");
        let (ret, name) = match head.rsplit_once(':') {
            Some((ret, name)) if !name.is_empty() => (ret.parse()?, name.to_string()),
            _ => return Err(format!("expected type:name type:arg .., found {s:?}")),
        };
        let param = |w: &str| match w.split(':').next().unwrap_or(w).parse()? {
            Type::Nil => Err("a parameter cannot have type nil".to_string()),
            t => Ok(t),
        };
        Ok(Sig { name, params: words.map(param).collect::<Result<_, _>>()?, ret })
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

const MAGIC: &[u8; 4] = b"TVM1";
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
            }
        }
        fn sig(o: &mut Vec<u8>, s: &Sig) {
            n(o, s.name.len());
            o.extend(s.name.as_bytes());
            n(o, s.params.len());
            s.params.iter().for_each(|&t| ty(o, t));
            ty(o, s.ret);
        }
        let o = &mut MAGIC.to_vec();
        n(o, self.consts.len());
        self.consts.iter().for_each(|c| o.extend(c.to_le_bytes()));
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
            _ => Err(DecodeError("unknown type")),
        }
    }
    fn sig(&mut self) -> Result<Sig, DecodeError> {
        let len = self.n()? as usize;
        if len > self.0.len() {
            return Err(DecodeError("truncated"));
        }
        let (name, rest) = self.0.split_at(len);
        let name = std::str::from_utf8(name).map_err(|_| DecodeError("name is not UTF-8"))?;
        self.0 = rest;
        let mut params = Vec::new();
        for _ in 0..self.n()? {
            params.push(self.ty()?);
        }
        Ok(Sig { name: name.to_string(), params, ret: self.ty()? })
    }
}
