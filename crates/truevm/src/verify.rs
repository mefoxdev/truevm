use crate::bytecode::{ArrayRef, Code, Elem, Module, Type, NO_HOST_RETURN};
use crate::record::{Field, Struct};
use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyError {
    pub func: String,
    pub pc: usize,
    pub msg: &'static str,
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "rejected bytecode: {} at {}:{}", self.msg, self.func, self.pc)
    }
}

/// Checks that running the module cannot index out of bounds or loop without
/// paying fuel. Only `Back` and `ForLoop` may jump backwards; both charge fuel.
/// Array indexes are not known here, so the VM checks them on every access.
pub fn verify(m: &Module) -> Result<(), VerifyError> {
    let top = |msg| VerifyError { func: "<module>".into(), pc: 0, msg };
    if m.ranges.iter().any(|(lo, hi)| lo > hi) {
        return Err(top("empty range"));
    }
    for s in m.hosts.iter().chain(m.funcs.iter().map(|f| &f.sig)) {
        for t in s.params.iter().chain([&s.ret]) {
            if let Type::Int { lo, hi } | Type::Array { of: Elem::Int { lo, hi }, .. } = t {
                if lo > hi {
                    return Err(top("empty integer type"));
                }
            }
        }
    }
    for s in m.hosts.iter().chain(m.funcs.iter().map(|f| &f.sig)) {
        let known = |t: &Type| !matches!(t, Type::Struct { id, .. } if *id as usize >= s.structs.len());
        if !s.params.iter().chain([&s.ret]).all(known) {
            return Err(top("unknown struct"));
        }
        for st in &s.structs {
            let sane = |f: &Field| match *f {
                Field::One(of) | Field::Array(of, _) => of.range().0 <= of.range().1,
                Field::Text(_) => true,
            };
            let slots = st.fields.iter().try_fold(0usize, |n, (_, f)| n.checked_add(f.slots()));
            if !slots.is_some_and(|n| (1..=Struct::MAX_SLOTS).contains(&n)) || !st.fields.iter().all(|(_, f)| sane(f)) {
                return Err(top("impossible struct"));
            }
        }
    }
    if m.hosts.iter().any(|s| matches!(s.ret, Type::Array { .. } | Type::Struct { .. })) {
        return Err(top(NO_HOST_RETURN));
    }
    for f in &m.funcs {
        let len = f.code.len();
        let bad = |pc, msg| Err(VerifyError { func: f.sig.name.clone(), pc, msg });
        if f.nregs == 0 || f.sig.params.len() > f.nregs as usize {
            return bad(0, "too few registers for the arguments");
        }
        if len > u16::MAX as usize {
            return bad(0, "function too long");
        }
        if let Some(g) = f.guard {
            match m.funcs.get(g as usize) {
                Some(g) if g.sig.params == f.sig.params && g.sig.ret == Type::Bool && f.sig.structs.starts_with(&g.sig.structs) => {}
                _ => return bad(0, "guard does not match the function"),
            }
        }
        match f.code.last() {
            Some(op) if matches!(op.code, Code::Ret | Code::Jmp | Code::Back) => {}
            _ => return bad(len, "control can fall off the end"),
        }
        for (pc, op) in f.code.iter().enumerate() {
            let reg = |r: u16| r < f.nregs;
            let fwd = |t: u16| (t as usize) > pc && (t as usize) < len;
            let back = |t: u16| (t as usize) <= pc;
            let window = |s: &crate::Sig| {
                reg(op.b) && op.b as usize + s.params.len() <= f.nregs as usize
            };
            use Code::*;
            let ok = match op.code {
                // a = dst, b:c = immediate
                LdI => reg(op.a),
                // a = dst, b = constant index
                LdK => reg(op.a) && (op.b as usize) < m.consts.len(),
                // a = dst, b = src (AddI: c = signed immediate)
                Mov | AddI => reg(op.a) && reg(op.b),
                // a = dst, b and c = operands
                Add | Sub | Mul | Div | Rem | Lt | Le | Eq | Ne => {
                    reg(op.a) && reg(op.b) && reg(op.c)
                }
                // a = target
                Jmp => fwd(op.a),
                Back => back(op.a),
                // a = condition, b = target
                Jz | Jnz => reg(op.a) && fwd(op.b),
                // a and b = operands, c = target
                JLt | JLe | JEq | JNe => reg(op.a) && reg(op.b) && fwd(op.c),
                ForLoop => reg(op.a) && reg(op.b) && back(op.c) && pc + 1 < len,
                // a = dst, b = src, c = bit width
                WrapS | WrapU => reg(op.a) && reg(op.b) && (1..=63).contains(&op.c),
                // a = dst, b = src, c = range index
                Clamp | Check => {
                    reg(op.a) && reg(op.b) && (op.c as usize) < m.ranges.len()
                }
                // a = callee, b = first argument, also receives the result
                Call => m.funcs.get(op.a as usize).is_some_and(|g| window(&g.sig)),
                Host => m.hosts.get(op.a as usize).is_some_and(window),
                Ret => reg(op.a),
                // a = dst, b = first slot of the elements, c = constant index
                // of the layout
                Array => {
                    let layout = m.consts.get(op.c as usize).map(|&c| ArrayRef(c));
                    reg(op.a) && layout.is_some_and(|l| {
                        l.is_layout() && op.b as usize + l.slots() <= f.nregs as usize
                    })
                }
                // a = array, b = value of every element
                Fill => reg(op.a) && reg(op.b),
                // a = dst, b = array, c = index
                Load => reg(op.a) && reg(op.b) && reg(op.c),
                // a = array, b = index, c = value
                Store => reg(op.a) && reg(op.b) && reg(op.c),
                // a = dst, b = array
                Len => reg(op.a) && reg(op.b),
                // a = array to change, b = array to copy, as often as it fits
                Copy => reg(op.a) && reg(op.b),
                // a = dst, b = array, c = first of two registers: from and to
                Slice => reg(op.a) && reg(op.b) && (op.c as usize) + 1 < f.nregs as usize,
                // a = dst, b and c = arrays
                Same => reg(op.a) && reg(op.b) && reg(op.c),
                // a = dst, b = first element (Join: first array to put together),
                // c = constant index of the layout, whose length says how many
                Pack | Join => {
                    let layout = m.consts.get(op.c as usize).map(|&c| ArrayRef(c));
                    reg(op.a) && layout.is_some_and(|l| {
                        l.is_layout() && op.b as usize + l.len() as usize <= f.nregs as usize
                    })
                }
                // a = dst, b = number to write in decimal
                Digits => reg(op.a) && reg(op.b),
                // a = dst, b = struct, c = slot
                Get => reg(op.a) && reg(op.b),
                // a = struct, b = slot, c = value
                Put => reg(op.a) && reg(op.c),
                // a = dst, b = struct, c = constant index: layout of an array or
                // of the longest text, placed at its slot
                Inner | Text => reg(op.a) && reg(op.b) && (op.c as usize) < m.consts.len(),
                // a = struct, b = text, c as for Text
                SetText => reg(op.a) && reg(op.b) && (op.c as usize) < m.consts.len(),
                // a = how far the arena has grown
                Mark | Release => reg(op.a),
                // a = array to keep, also dst; b = mark to go back to
                Keep => reg(op.a) && reg(op.b),
            };
            if !ok {
                return bad(pc, "invalid operand");
            }
        }
    }
    Ok(())
}
