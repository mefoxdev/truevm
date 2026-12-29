//! Arrays the host lends to a script for one call.
//!
//! The script never sees the host's memory. Its copy lies at the bottom of the
//! register stack, below every frame, and is erased when the call ends. The host
//! gets the changes only if the whole call succeeded.

use crate::bytecode::{ArrayRef, Elem};
use crate::interp::Trap;

/// An argument for `Instance::call_with`. Made with `into()` from an `i64` or a
/// mutable slice, array or `Vec` of integers or bools.
pub enum Arg<'a> {
    Number(i64),
    Array(Box<dyn HostArray + 'a>),
}

/// Memory of the host that holds an array. Already implemented for slices; do it
/// for your own type if the elements do not lie next to each other.
pub trait HostArray {
    fn length(&self) -> usize;
    /// The smallest and the largest value an element can hold.
    fn range(&self) -> (i64, i64);
    /// Reads `out.len()` elements starting with `first`.
    fn read(&self, first: usize, out: &mut [i64]);
    /// Writes elements starting with `first`. The values are within `range`.
    fn write(&mut self, first: usize, values: &[i64]);
}

/// Types that slices given to a script may hold.
pub trait Element: Copy {
    const RANGE: (i64, i64);
    fn get(self) -> i64;
    fn new(v: i64) -> Self;
}

macro_rules! integers {
    ($($t:ty)*) => {$(
        impl Element for $t {
            const RANGE: (i64, i64) = (<$t>::MIN as i64, <$t>::MAX as i64);
            fn get(self) -> i64 { self as i64 }
            fn new(v: i64) -> $t { v as $t }
        }
    )*};
}
integers!(i8 u8 i16 u16 i32 u32 i64);

impl Element for bool {
    const RANGE: (i64, i64) = (0, 1);
    fn get(self) -> i64 {
        self as i64
    }
    fn new(v: i64) -> bool {
        v != 0
    }
}

impl<T: Element> HostArray for &mut [T] {
    fn length(&self) -> usize {
        self.len()
    }
    fn range(&self) -> (i64, i64) {
        T::RANGE
    }
    fn read(&self, first: usize, out: &mut [i64]) {
        out.iter_mut().zip(&self[first..]).for_each(|(o, x)| *o = x.get());
    }
    fn write(&mut self, first: usize, values: &[i64]) {
        self[first..].iter_mut().zip(values).for_each(|(x, &v)| *x = T::new(v));
    }
}

impl From<i64> for Arg<'_> {
    fn from(v: i64) -> Self {
        Arg::Number(v)
    }
}
impl<'a, T: Element> From<&'a mut [T]> for Arg<'a> {
    fn from(s: &'a mut [T]) -> Self {
        Arg::Array(Box::new(s))
    }
}
impl<'a, T: Element, const N: usize> From<&'a mut [T; N]> for Arg<'a> {
    fn from(s: &'a mut [T; N]) -> Self {
        Arg::from(&mut s[..])
    }
}
impl<'a, T: Element> From<&'a mut Vec<T>> for Arg<'a> {
    fn from(s: &'a mut Vec<T>) -> Self {
        Arg::from(&mut s[..])
    }
}

/// Elements move through a small buffer, this many at a time.
const CHUNK: usize = 64;

/// The first element and the size of each chunk.
fn chunks(len: usize) -> impl Iterator<Item = (usize, usize)> {
    (0..len).step_by(CHUNK).map(move |first| (first, CHUNK.min(len - first)))
}

fn inside(values: &[i64], (lo, hi): (i64, i64)) -> Result<(), Trap> {
    match values.iter().find(|&&v| v < lo || v > hi) {
        Some(&value) => Err(Trap::OutOfRange { value }),
        None => Ok(()),
    }
}

fn load(copy: ArrayRef, stack: &[i64], first: usize, out: &mut [i64]) {
    for (k, o) in out.iter_mut().enumerate() {
        *o = copy.load(stack, (first + k) as i64).unwrap_or(0);
    }
}

/// Copies the host's array in, checking every element.
pub(crate) fn copy_in(from: &dyn HostArray, of: Elem, copy: ArrayRef, stack: &mut [i64]) -> Result<(), Trap> {
    let mut buf = [0; CHUNK];
    for (first, n) in chunks(from.length()) {
        from.read(first, &mut buf[..n]);
        inside(&buf[..n], of.range())?;
        for (k, &v) in buf[..n].iter().enumerate() {
            copy.store(stack, (first + k) as i64, v);
        }
    }
    Ok(())
}

/// Checks that the script left only values which its own type allows (the bytecode
/// may be hand-made) and which fit the host's array.
pub(crate) fn check_out(to: &dyn HostArray, of: Elem, copy: ArrayRef, stack: &[i64]) -> Result<(), Trap> {
    let ((lo, hi), (host_lo, host_hi)) = (of.range(), to.range());
    let mut buf = [0; CHUNK];
    for (first, n) in chunks(to.length()) {
        load(copy, stack, first, &mut buf[..n]);
        inside(&buf[..n], (lo.max(host_lo), hi.min(host_hi)))?;
    }
    Ok(())
}

/// Gives the host what changed. An array the script only read is not written to,
/// so it may be shared or lie in read-only memory.
pub(crate) fn copy_out(to: &mut dyn HostArray, copy: ArrayRef, stack: &[i64]) {
    let (mut new, mut old) = ([0; CHUNK], [0; CHUNK]);
    for (first, n) in chunks(to.length()) {
        load(copy, stack, first, &mut new[..n]);
        to.read(first, &mut old[..n]);
        if new[..n] != old[..n] {
            to.write(first, &new[..n]);
        }
    }
}
