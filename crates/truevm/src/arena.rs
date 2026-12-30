//! Arrays that a script makes while it runs: joined strings, returned arrays.
//!
//! They take the stack from its far end and grow towards the registers, so they
//! share one limit with them. Nothing is freed one by one: the compiler notes how
//! far the arena has grown (`Mark`) and later goes back to that point (`Release`),
//! at the end of a loop's step and of a function. `Keep` goes back too, but
//! carries one array over, which is how a function returns it.
//!
//! The language cannot change these arrays, and neither can bytecode: `Store` only
//! reaches what lies below the highest register.
//!
//! These functions stay out of the interpreter's loop, which is slower when large.

use crate::bytecode::ArrayRef;
use crate::interp::Trap;
use crate::record::BYTE;

pub(crate) struct Arena {
    /// The arena is everything from here to the end of the stack.
    low: usize,
    /// The lowest it has been in this call; from there on the stack is not clean.
    lowest: usize,
}

type Made = Result<ArrayRef, Trap>;


impl Arena {
    pub fn new(stack: &[i64]) -> Arena {
        Arena { low: stack.len(), lowest: stack.len() }
    }

    pub fn wipe(&mut self, stack: &mut [i64]) {
        stack[self.lowest..].fill(0);
        *self = Arena::new(stack);
    }

    /// Where the registers have to stop. Also what `Mark` remembers.
    #[inline(always)]
    pub fn low(&self) -> usize {
        self.low
    }

    /// Room for `len` elements like those of `layout`. `top` is the first slot
    /// that registers do not use.
    fn make(&mut self, layout: ArrayRef, len: i64, top: usize) -> Made {
        let array = layout.resized(len).ok_or(Trap::StackOverflow)?;
        let low = self.low.checked_sub(array.slots()).filter(|&low| low >= top);
        self.low = low.ok_or(Trap::StackOverflow)?;
        self.lowest = self.lowest.min(self.low);
        Ok(array.at(self.low))
    }

    pub fn release(&mut self, mark: i64, end: usize) -> Result<(), Trap> {
        match usize::try_from(mark) {
            Ok(low) if (self.low..=end).contains(&low) => {
                self.low = low;
                Ok(())
            }
            _ => Err(Trap::OutOfRange { value: mark }),
        }
    }

    /// Goes back to `mark`, but keeps a copy of `from`. The two may overlap.
    /// Below `floor` lie the constants, which need no copy.
    #[inline(never)]
    pub fn keep(&mut self, stack: &mut [i64], from: ArrayRef, mark: i64, floor: usize, top: usize) -> Made {
        self.release(mark, stack.len())?;
        if from.end() <= floor {
            return Ok(from);
        }
        let to = self.make(from, from.len(), top)?;
        let len = from.len();
        match to.is_before(from) {
            true => copy(stack, from, to, 0, 0..len)?,
            false => copy(stack, from, to, 0, (0..len).rev())?,
        }
        Ok(to)
    }

    /// One array out of several, whose references are in `regs`.
    #[inline(never)]
    pub fn join(
        &mut self, stack: &mut [i64], regs: std::ops::Range<usize>, layout: ArrayRef, len: i64, top: usize,
    ) -> Made {
        let to = self.make(layout, len, top)?;
        let mut at = 0;
        for r in regs {
            let from = ArrayRef(stack[r]);
            copy(stack, from, to, at, 0..from.len())?;
            at += from.len();
        }
        Ok(to)
    }

    /// An array of the numbers in `regs`.
    #[inline(never)]
    pub fn pack(&mut self, stack: &mut [i64], regs: std::ops::Range<usize>, layout: ArrayRef, top: usize) -> Made {
        let to = self.make(layout, layout.len(), top)?;
        for (i, r) in regs.enumerate() {
            to.store(stack, 0, i as i64, stack[r]);
        }
        Ok(to)
    }

    /// A number as decimal text.
    #[inline(never)]
    pub fn digits(&mut self, stack: &mut [i64], v: i64, top: usize) -> Made {
        let text = v.to_string();
        let to = self.make(ArrayRef::layout(BYTE, 1), text.len() as i64, top)?;
        for (i, b) in text.bytes().enumerate() {
            to.store(stack, 0, i as i64, b as i64);
        }
        Ok(to)
    }
}

/// Copies elements of `from`, in the given order, to `to` starting with `at`.
fn copy(
    stack: &mut [i64], from: ArrayRef, to: ArrayRef, at: i64, order: impl Iterator<Item = i64>,
) -> Result<(), Trap> {
    for i in order {
        let v = from.load(stack, i).ok_or(Trap::OutOfRange { value: i })?;
        to.store(stack, 0, at + i, v).ok_or(Trap::OutOfRange { value: i })?;
    }
    Ok(())
}

/// Fills an array with copies of another one that fits a whole number of times.
/// Bytecode may only write to the slots between `floor` and `top`.
#[inline(never)]
pub(crate) fn assign(stack: &mut [i64], from: ArrayRef, to: ArrayRef, floor: usize, top: usize) -> Result<(), Trap> {
    if from.len() != to.len() && (from.len() == 0 || to.len() % from.len() != 0) {
        return Err(Trap::OutOfRange { value: from.len() });
    }
    for i in 0..to.len() {
        let v = from.load(stack, i % from.len()).ok_or(Trap::OutOfRange { value: i })?;
        to.store(&mut stack[floor..top], floor, i, v).ok_or(Trap::OutOfRange { value: i })?;
    }
    Ok(())
}

/// The text in a field of a struct.
pub(crate) fn text(stack: &[i64], of: ArrayRef, field: ArrayRef) -> Option<ArrayRef> {
    let room = of.inner(field, 1)?;
    let n = of.load(stack, field.first() as i64)?;
    room.resized(n).filter(|_| n <= field.len()).map(|t| t.moved(room))
}

/// Writes a text into a field, with zeros after its end.
#[inline(never)]
pub(crate) fn set_text(
    stack: &mut [i64], to: ArrayRef, field: ArrayRef, text: ArrayRef, floor: usize, top: usize,
) -> Result<(), Trap> {
    let bad = Trap::OutOfRange { value: text.len() };
    let Some(room) = to.inner(field, 1).filter(|_| text.len() <= field.len()) else { return Err(bad) };
    // The text may be a part of the old one, which then starts no earlier.
    for i in 0..text.len() {
        let v = text.load(stack, i).ok_or(Trap::OutOfRange { value: i })?;
        room.store(&mut stack[floor..top], floor, i, v).ok_or(Trap::OutOfRange { value: i })?;
    }
    let all = room.resized(room.slots() as i64 * 8).map_or(room, |a| a.moved(room));
    for i in text.len()..all.len() {
        all.store(&mut stack[floor..top], floor, i, 0).ok_or(Trap::OutOfRange { value: i })?;
    }
    let n = text.len();
    to.store(&mut stack[floor..top], floor, field.first() as i64, n).ok_or(bad)
}

/// Whether two arrays are equal, and how many elements it took to find out. Looks
/// at no more than `limit` elements.
#[inline(never)]
pub(crate) fn same(stack: &[i64], a: ArrayRef, b: ArrayRef, limit: u64) -> Result<(bool, u64), Trap> {
    if a.len() != b.len() {
        return Ok((false, 0));
    }
    let n = (a.len() as u64).min(limit) as i64;
    for i in 0..n {
        let bad = Trap::OutOfRange { value: i };
        let (Some(x), Some(y)) = (a.load(stack, i), b.load(stack, i)) else { return Err(bad) };
        if x != y {
            return Ok((false, i as u64 + 1));
        }
    }
    Ok((true, a.len() as u64))
}
