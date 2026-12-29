use crate::bytecode::{ArrayRef, Code, Module, Op, Sig, Type};
use crate::lend::{check_out, copy_in, copy_out, Arg};
use crate::verify::{verify, VerifyError};
use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Trap {
    OutOfFuel,
    StackOverflow,
    DivideByZero,
    /// A `check` failed, a value crossing the host boundary broke its type, or
    /// bytecode from another compiler used an index outside an array.
    OutOfRange { value: i64 },
    /// The host called a function without meeting its `requires`.
    Requires(String),
    NoSuchFunction(String),
    WrongArgCount { expected: usize, got: usize },
    /// The host passed a number for an array, or the other way round, or an array
    /// of a different length. `got` is the length, None for a number.
    WrongArg { position: usize, expected: Type, got: Option<usize> },
    Host(String),
}

impl fmt::Display for Trap {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Trap::OutOfFuel => write!(f, "out of fuel"),
            Trap::StackOverflow => write!(f, "stack limit reached"),
            Trap::DivideByZero => write!(f, "division by zero"),
            Trap::OutOfRange { value } => write!(f, "value {value} is out of range"),
            Trap::Requires(n) => write!(f, "arguments break the requires of {n}"),
            Trap::NoSuchFunction(n) => write!(f, "no function named {n}"),
            Trap::WrongArgCount { expected, got } => {
                write!(f, "expected {expected} arguments, got {got}")
            }
            Trap::WrongArg { position, expected, got } => {
                write!(f, "argument {position} must be {expected}, but it is ")?;
                match got {
                    Some(len) => write!(f, "an array of {len}"),
                    None => write!(f, "a number"),
                }
            }
            Trap::Host(m) => write!(f, "host error: {m}"),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LinkError {
    Verify(VerifyError),
    /// The module wants a function the host did not grant.
    NotGranted(String),
    /// Granted, but with a different signature.
    Signature { granted: String, wanted: String },
}

impl fmt::Display for LinkError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            LinkError::Verify(e) => e.fmt(f),
            LinkError::NotGranted(n) => write!(f, "host did not grant {n}"),
            LinkError::Signature { granted, wanted } => {
                write!(f, "the script declares ({wanted}), but the host grants ({granted})")
            }
        }
    }
}

type HostFn = Box<dyn FnMut(&[i64]) -> Result<i64, String>>;

/// The complete set of things a module may do to the outside world.
#[derive(Default)]
pub struct Host(Vec<(Sig, HostFn)>);

impl Host {
    pub fn new() -> Host {
        Host::default()
    }
    /// Grants one function. `sig` is written as in the script's `extern`:
    /// `uint8:health int16:id`.
    pub fn grant(
        mut self,
        sig: &str,
        f: impl FnMut(&[i64]) -> Result<i64, String> + 'static,
    ) -> Result<Host, String> {
        self.add(sig, f)?;
        Ok(self)
    }

    /// `grant` for building a host in a loop.
    pub fn add(
        &mut self,
        sig: &str,
        f: impl FnMut(&[i64]) -> Result<i64, String> + 'static,
    ) -> Result<(), String> {
        let sig: Sig = sig.parse()?;
        if self.0.iter().any(|(s, _)| s.name == sig.name) {
            return Err(format!("{} is already granted", sig.name));
        }
        self.0.push((sig, Box::new(f)));
        Ok(())
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// Upper bound on executed instructions, per `call`.
    pub fuel: u64,
    /// Register stack size in 8-byte slots.
    pub stack: usize,
    /// Maximum call depth.
    pub depth: usize,
}

impl Default for Limits {
    fn default() -> Limits {
        Limits { fuel: 100_000_000, stack: 16 * 1024, depth: 1024 }
    }
}

pub struct Instance {
    module: Module,
    hosts: Vec<HostFn>,
    limits: Limits,
    stack: Vec<i64>,
    /// How much of the stack was used: above it there are only zeros.
    top: usize,
    fuel_left: u64,
}

impl Instance {
    pub fn new(module: Module, host: Host, limits: Limits) -> Result<Instance, LinkError> {
        verify(&module).map_err(LinkError::Verify)?;
        let mut granted: Vec<_> = host.0.into_iter().map(Some).collect();
        let mut hosts = Vec::new();
        for want in &module.hosts {
            let slot = granted
                .iter_mut()
                .find(|g| g.as_ref().is_some_and(|(s, _)| s.name == want.name))
                .ok_or_else(|| LinkError::NotGranted(want.name.clone()))?;
            let Some((granted, f)) = slot.take() else { continue };
            if granted != *want {
                return Err(LinkError::Signature { granted: granted.to_string(), wanted: want.to_string() });
            }
            hosts.push(f);
        }
        // References to arrays have 32 bits for a slot.
        let slots = limits.stack.min(u32::MAX as usize);
        Ok(Instance { module, hosts, limits, stack: vec![0; slots], top: 0, fuel_left: limits.fuel })
    }

    pub fn module(&self) -> &Module {
        &self.module
    }

    /// Fuel spent by the last `call`, including one that trapped.
    pub fn fuel_used(&self) -> u64 {
        self.limits.fuel - self.fuel_left
    }

    /// Calls a function by name. Bools are 0 and 1; a nil result is 0.
    pub fn call(&mut self, name: &str, args: &[i64]) -> Result<i64, Trap> {
        self.call_with(name, args.iter().map(|&v| Arg::Number(v)))
    }

    /// `call` for functions that take arrays. The script works on copies, and
    /// the host's arrays change only if the call returns `Ok`.
    ///
    /// `vm.call_with("tick", [5.into(), (&mut screen).into()])`
    pub fn call_with<'a>(
        &mut self, name: &str, args: impl IntoIterator<Item = Arg<'a>>,
    ) -> Result<i64, Trap> {
        self.fuel_left = self.limits.fuel;
        self.wipe(); // something is left only if a host function panicked
        let r = self.enter(name, args.into_iter().collect());
        self.wipe();
        r
    }

    /// Nothing survives a call, not even for hand-made bytecode that reads
    /// registers it has never written.
    fn wipe(&mut self) {
        self.stack[..self.top].fill(0);
        self.top = 0;
    }

    fn enter(&mut self, name: &str, mut args: Vec<Arg>) -> Result<i64, Trap> {
        let id = self
            .module
            .funcs
            .iter()
            .position(|f| f.sig.name == name)
            .ok_or_else(|| Trap::NoSuchFunction(name.into()))?;
        let f = &self.module.funcs[id];
        if args.len() != f.sig.params.len() {
            return Err(Trap::WrongArgCount { expected: f.sig.params.len(), got: args.len() });
        }
        // What the first registers will hold. Arrays go below the first frame.
        let mut regs = Vec::with_capacity(args.len());
        for (i, (arg, &expected)) in args.iter().zip(&f.sig.params).enumerate() {
            let wrong = |got| Err(Trap::WrongArg { position: i + 1, expected, got });
            regs.push(match (arg, expected) {
                (Arg::Number(_), Type::Array { .. }) => return wrong(None),
                (&Arg::Number(v), t) => {
                    check_all(&[t], &[v])?;
                    v
                }
                (Arg::Array(a), Type::Array { of, len }) => {
                    let n = a.length();
                    if len.is_some_and(|len| len as usize != n) {
                        return wrong(Some(n));
                    }
                    let n = u32::try_from(n).ok().filter(|&n| n <= ArrayRef::MAX_LEN);
                    let copy = ArrayRef::layout(of, n.ok_or(Trap::StackOverflow)?).at(self.top);
                    if copy.slots() > self.stack.len() - self.top {
                        return Err(Trap::StackOverflow);
                    }
                    self.top += copy.slots();
                    copy_in(&**a, of, copy, &mut self.stack)?;
                    copy.0
                }
                (Arg::Array(a), _) => return wrong(Some(a.length())),
            });
        }
        let (ret, guard, base) = (f.sig.ret, f.guard, self.top);
        if let Some(g) = guard {
            if self.run(g as usize, &regs, base)? != 1 {
                return Err(Trap::Requires(name.into()));
            }
        }
        let mut v = self.run(id, &regs, base)?;
        if ret == Type::Nil {
            v = 0;
        } else {
            check_all(&[ret], &[v])?;
        }
        // First make sure that everything fits, then change the host's memory.
        let mut lent: Vec<_> = args
            .iter_mut()
            .zip(&self.module.funcs[id].sig.params)
            .zip(&regs)
            .filter_map(|((arg, &t), &r)| match (arg, t) {
                (Arg::Array(a), Type::Array { of, .. }) => Some((a, of, ArrayRef(r))),
                _ => None,
            })
            .collect();
        lent.iter().try_for_each(|(a, of, copy)| check_out(&***a, *of, *copy, &self.stack))?;
        lent.iter_mut().for_each(|(a, _, copy)| copy_out(&mut ***a, *copy, &self.stack));
        Ok(v)
    }

    /// Runs a function with its frame at `base`.
    fn run(&mut self, id: usize, args: &[i64], base: usize) -> Result<i64, Trap> {
        let m = &self.module;
        let end = base + m.funcs[id].nregs as usize;
        if end > self.stack.len() {
            return Err(Trap::StackOverflow);
        }
        self.top = self.top.max(end);
        self.stack[base..base + args.len()].copy_from_slice(args);
        let stack = &mut self.stack[..];
        let mut code: &[Op] = &m.funcs[id].code;
        let (mut pc, mut fp) = (0usize, base);
        // Callers to return to: code, pc and frame base.
        let mut frames: Vec<(&[Op], usize, usize)> = Vec::new();
        let max_depth = self.limits.depth;
        // Kept in a local for speed; every way out stores it back.
        let mut fuel = self.fuel_left;
        macro_rules! tri {
            ($r:expr) => {
                match $r {
                    Ok(v) => v,
                    Err(trap) => {
                        self.fuel_left = fuel;
                        return Err(trap);
                    }
                }
            };
        }
        macro_rules! burn {
            ($n:expr) => {
                match fuel.checked_sub($n as u64) {
                    Some(left) => fuel = left,
                    None => {
                        self.fuel_left = 0;
                        return Err(Trap::OutOfFuel);
                    }
                }
            };
        }
        macro_rules! r {
            ($i:expr) => {
                stack[fp + $i as usize]
            };
        }
        burn!(code.len());
        loop {
            let op = code[pc];
            pc += 1;
            macro_rules! bin {
                ($f:expr) => {
                    r!(op.a) = $f(r!(op.b), r!(op.c))
                };
            }
            macro_rules! jump {
                ($c:expr, $t:expr) => {
                    if $c {
                        pc = $t as usize
                    }
                };
            }
            match op.code {
                Code::LdI => r!(op.a) = op.imm32() as i64,
                Code::LdK => r!(op.a) = m.consts[op.b as usize],
                Code::Mov => r!(op.a) = r!(op.b),
                Code::Add => bin!(i64::wrapping_add),
                Code::Sub => bin!(i64::wrapping_sub),
                Code::Mul => bin!(i64::wrapping_mul),
                Code::Div | Code::Rem => {
                    let d = r!(op.c);
                    if d == 0 {
                        tri!(Err(Trap::DivideByZero));
                    }
                    let n = r!(op.b);
                    // 32-bit division is several times faster on many CPUs.
                    let small = (n | d) as u64 >> 32 == 0;
                    r!(op.a) = match (op.code == Code::Div, small) {
                        (true, true) => (n as u32 / d as u32) as i64,
                        (false, true) => (n as u32 % d as u32) as i64,
                        (true, false) => n.wrapping_div(d),
                        (false, false) => n.wrapping_rem(d),
                    };
                }
                Code::AddI => r!(op.a) = r!(op.b).wrapping_add(op.c as i16 as i64),
                Code::Lt => bin!(|x, y| (x < y) as i64),
                Code::Le => bin!(|x, y| (x <= y) as i64),
                Code::Eq => bin!(|x, y| (x == y) as i64),
                Code::Ne => bin!(|x, y| (x != y) as i64),
                Code::Jmp => pc = op.a as usize,
                Code::Jz => jump!(r!(op.a) == 0, op.b),
                Code::Jnz => jump!(r!(op.a) != 0, op.b),
                Code::JLt => jump!(r!(op.a) < r!(op.b), op.c),
                Code::JLe => jump!(r!(op.a) <= r!(op.b), op.c),
                Code::JEq => jump!(r!(op.a) == r!(op.b), op.c),
                Code::JNe => jump!(r!(op.a) != r!(op.b), op.c),
                Code::Back => {
                    burn!(pc - op.a as usize);
                    pc = op.a as usize;
                }
                Code::ForLoop => {
                    let i = r!(op.a).wrapping_add(1);
                    r!(op.a) = i;
                    if i < r!(op.b) {
                        burn!(pc - op.c as usize);
                        pc = op.c as usize;
                    }
                }
                Code::WrapS => {
                    let s = 64 - op.c as u32;
                    r!(op.a) = r!(op.b) << s >> s;
                }
                Code::WrapU => r!(op.a) = r!(op.b) & ((1i64 << op.c) - 1),
                Code::Clamp => {
                    let (lo, hi) = m.ranges[op.c as usize];
                    r!(op.a) = r!(op.b).clamp(lo, hi);
                }
                Code::Check => {
                    let (lo, hi) = m.ranges[op.c as usize];
                    let value = r!(op.b);
                    if value < lo || value > hi {
                        tri!(Err(Trap::OutOfRange { value }));
                    }
                    r!(op.a) = value;
                }
                Code::Call => {
                    let f = &m.funcs[op.a as usize];
                    let base = fp + op.b as usize;
                    let end = base + f.nregs as usize;
                    if frames.len() >= max_depth {
                        tri!(Err(Trap::StackOverflow));
                    }
                    // Rare: the stack has never been this deep in this call.
                    if end > self.top {
                        if end > stack.len() {
                            tri!(Err(Trap::StackOverflow));
                        }
                        self.top = end;
                    }
                    burn!(f.code.len());
                    frames.push((code, pc, fp));
                    code = &f.code;
                    pc = 0;
                    fp = base;
                }
                Code::Host => {
                    let sig = &m.hosts[op.a as usize];
                    let base = fp + op.b as usize;
                    let args = &stack[base..base + sig.params.len()];
                    tri!(check_all(&sig.params, args));
                    let v = tri!(self.hosts[op.a as usize](args).map_err(Trap::Host));
                    tri!(check_all(&[sig.ret], &[v]));
                    stack[base] = v;
                }
                Code::Ret => {
                    let v = r!(op.a);
                    let Some(caller) = frames.pop() else {
                        self.fuel_left = fuel;
                        return Ok(v);
                    };
                    stack[fp] = v;
                    (code, pc, fp) = caller;
                }
                Code::Array => {
                    r!(op.a) = ArrayRef(m.consts[op.c as usize]).at(fp + op.b as usize).0
                }
                Code::Fill => {
                    let (array, value) = (ArrayRef(r!(op.a)), r!(op.b));
                    burn!(array.slots());
                    // Only below `top`: the rest would not be wiped.
                    match array.all(&mut stack[..self.top]) {
                        Some(slots) => slots.fill(array.pattern(value)),
                        None => tri!(Err(Trap::OutOfRange { value: array.len() })),
                    }
                }
                Code::Load => {
                    let i = r!(op.c);
                    r!(op.a) = match ArrayRef(r!(op.b)).load(stack, i) {
                        Some(v) => v,
                        None => tri!(Err(Trap::OutOfRange { value: i })),
                    };
                }
                Code::Store => {
                    let (i, v) = (r!(op.b), r!(op.c));
                    if ArrayRef(r!(op.a)).store(&mut stack[..self.top], i, v).is_none() {
                        tri!(Err(Trap::OutOfRange { value: i }));
                    }
                }
                Code::Len => r!(op.a) = ArrayRef(r!(op.b)).len(),
            }
        }
    }
}

fn check_all(types: &[Type], values: &[i64]) -> Result<(), Trap> {
    match types.iter().zip(values).find(|(t, v)| !t.accepts(**v)) {
        Some((_, &value)) => Err(Trap::OutOfRange { value }),
        None => Ok(()),
    }
}
