use crate::bytecode::{ArrayRef, Code, Module, Op, Sig, Type};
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
    /// The host called a function that takes an array.
    NeedsArray(String),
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
            Trap::NeedsArray(n) => {
                write!(f, "{n} takes an array, so only the script itself can call it")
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
        Ok(Instance { module, hosts, limits, stack: vec![0; slots], fuel_left: limits.fuel })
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
        self.fuel_left = self.limits.fuel;
        let id = self
            .module
            .funcs
            .iter()
            .position(|f| f.sig.name == name)
            .ok_or_else(|| Trap::NoSuchFunction(name.into()))?;
        let f = &self.module.funcs[id];
        if f.sig.params.iter().any(|t| matches!(t, Type::Array { .. })) {
            return Err(Trap::NeedsArray(name.into()));
        }
        if args.len() != f.sig.params.len() {
            return Err(Trap::WrongArgCount { expected: f.sig.params.len(), got: args.len() });
        }
        check_all(&f.sig.params, args)?;
        let ret = f.sig.ret;
        if let Some(g) = f.guard {
            if self.run(g as usize, args)? != 1 {
                return Err(Trap::Requires(name.into()));
            }
        }
        let v = self.run(id, args)?;
        if ret == Type::Nil {
            return Ok(0);
        }
        check_all(&[ret], &[v])?;
        Ok(v)
    }

    fn run(&mut self, id: usize, args: &[i64]) -> Result<i64, Trap> {
        let m = &self.module;
        if m.funcs[id].nregs as usize > self.stack.len() {
            return Err(Trap::StackOverflow);
        }
        self.stack[..args.len()].copy_from_slice(args);
        let stack = &mut self.stack[..];
        let mut code: &[Op] = &m.funcs[id].code;
        let (mut pc, mut fp) = (0usize, 0usize);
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
                    if frames.len() >= max_depth
                        || base + f.nregs as usize > stack.len()
                    {
                        tri!(Err(Trap::StackOverflow));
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
                    match array.all(stack) {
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
                    if ArrayRef(r!(op.a)).store(stack, i, v).is_none() {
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
