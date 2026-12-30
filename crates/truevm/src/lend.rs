//! Arrays that cross the border between the host and a script.
//!
//! The host lends its own for one call. The script never sees the host's memory:
//! its copy lies at the bottom of the register stack, below every frame, and is
//! erased when the call ends. The host gets the changes only if the whole call
//! succeeded.
//!
//! The script's arrays the host can only look at, through a `View`.

use crate::bytecode::{ArrayRef, Elem};
use crate::interp::Trap;
use crate::record::{Count, Struct, SLOT};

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

/// What a function given to `Host::grant_with` receives.
#[derive(Clone, Copy)]
pub enum Value<'a> {
    Number(i64),
    Array(View<'a>),
}

/// A script's array, for the host to read. Every element has been checked against
/// the type in the signature.
#[derive(Clone, Copy)]
pub struct View<'a> {
    array: ArrayRef,
    of: Elem,
    stack: &'a [i64],
}

impl<'a> View<'a> {
    pub(crate) fn new(r: i64, of: Elem, len: Option<u32>, stack: &'a [i64]) -> Result<View<'a>, Trap> {
        let view = View { array: ArrayRef(r), of, stack };
        let n = view.array.len();
        if len.is_some_and(|len| len as i64 != n) {
            return Err(Trap::OutOfRange { value: n });
        }
        let (lo, hi) = of.range();
        for i in 0..n {
            let v = view.array.load(stack, i).ok_or(Trap::OutOfRange { value: i })?;
            if v < lo || v > hi {
                return Err(Trap::OutOfRange { value: v });
            }
        }
        Ok(view)
    }
    /// The slots of structs, see `Struct::unpack`.
    pub(crate) fn structs(r: i64, st: &Struct, count: Count, stack: &'a [i64]) -> Result<View<'a>, Trap> {
        let array = ArrayRef(r);
        let bad = |value| Trap::OutOfRange { value };
        let slots = &stack[array.numbers(stack).ok_or(bad(array.len()))?];
        let right = match count {
            Count::One => slots.len() == st.slots(),
            Count::Exactly(n) => slots.len() == st.slots() * n as usize,
            Count::Any => slots.len().is_multiple_of(st.slots()),
        };
        if !right {
            return Err(bad(array.len()));
        }
        slots.chunks_exact(st.slots()).try_for_each(|one| st.check(&mut one.to_vec())).map_err(bad)?;
        Ok(View { array, of: SLOT, stack })
    }
    /// A view of numbers the host already has.
    pub(crate) fn of_slots(of: Elem, slots: &'a [i64]) -> View<'a> {
        let whole = Elem::Int { lo: i64::MIN, hi: i64::MAX };
        View { array: ArrayRef::layout(whole, slots.len() as u32), of, stack: slots }
    }
    pub fn len(&self) -> usize {
        self.array.len() as usize
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    /// The smallest and the largest value the type of the elements allows.
    pub fn range(&self) -> (i64, i64) {
        self.of.range()
    }
    pub fn holds_bools(&self) -> bool {
        self.of == Elem::Bool
    }
    pub fn iter(&self) -> impl Iterator<Item = i64> + 'a {
        let (array, stack) = (self.array, self.stack);
        (0..array.len()).map(move |i| array.load(stack, i).unwrap_or(0))
    }
    /// The elements, or None if one of them does not fit `T`.
    pub fn to_vec<T: Element>(&self) -> Option<Vec<T>> {
        let fits = |v: &i64| (T::RANGE.0..=T::RANGE.1).contains(v);
        self.iter().map(|v| fits(&v).then(|| T::new(v))).collect()
    }
    /// The bytes as text. Scripts do not have to write valid UTF-8: whatever is
    /// not becomes the replacement character.
    pub fn text(&self) -> String {
        String::from_utf8_lossy(&self.iter().map(|v| v as u8).collect::<Vec<_>>()).into_owned()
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
            copy.store(stack, 0, (first + k) as i64, v);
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
