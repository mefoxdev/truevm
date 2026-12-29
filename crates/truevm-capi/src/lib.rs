//! C API for TrueVM. `include/truevm.h` is the documentation; this file only
//! translates. All `unsafe` in the project lives here.
#![deny(unsafe_op_in_unsafe_fn)]
#![allow(clippy::missing_safety_doc)] // the contracts are in the header

use std::cell::UnsafeCell;
use std::ffi::{c_char, c_void, CStr, CString};
use std::ptr;
use std::sync::atomic::{AtomicBool, Ordering};
use truevm::{verify, Arg, Element, Host, HostArray, Instance, Limits, LinkError, Module, Trap, Value, View};

type Status = i32;
const OK: Status = 0;
const E_ARGUMENT: Status = 1;
#[cfg(feature = "compiler")]
const E_COMPILE: Status = 2;
const E_BYTECODE: Status = 3;
const E_LINK: Status = 4;
const E_BUSY: Status = 5;
const E_NO_FUNCTION: Status = 6;
const E_ARG_COUNT: Status = 7;
const TRAP_FUEL: Status = 100;
const TRAP_STACK: Status = 101;
const TRAP_DIVISION: Status = 102;
const TRAP_RANGE: Status = 103;
const TRAP_REQUIRES: Status = 104;
const TRAP_HOST: Status = 105;

type Failure = (Status, String);

pub struct TvmInstance {
    /// Set while a call runs. Guards `vm` against re-entry and other threads.
    busy: AtomicBool,
    vm: UnsafeCell<Instance>,
    /// What `tvm_result` last pointed to.
    result: UnsafeCell<Vec<i64>>,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct TvmLimits {
    fuel: u64,
    stack: usize,
    depth: usize,
}

type TvmHostFn =
    unsafe extern "C" fn(*mut c_void, *const i64, usize, *mut i64) -> i32;
type TvmHostFnWith =
    unsafe extern "C" fn(*mut c_void, *const TvmArg, usize, *mut i64) -> i32;

fn text(s: String) -> *mut c_char {
    // Messages can quote a script, which may contain NUL.
    CString::new(s.replace('\0', "\u{FFFD}")).map_or(ptr::null_mut(), CString::into_raw)
}

fn bad(msg: &str) -> Failure {
    (E_ARGUMENT, msg.into())
}

/// Writes the outcome of `r` through the out-pointers.
unsafe fn finish<T>(r: Result<T, Failure>, err: *mut *mut c_char, ok: impl FnOnce(T)) -> Status {
    let (status, msg) = match r {
        Ok(v) => {
            ok(v);
            (OK, ptr::null_mut())
        }
        Err((status, msg)) => (status, if err.is_null() { ptr::null_mut() } else { text(msg) }),
    };
    if !err.is_null() {
        unsafe { *err = msg };
    }
    status
}

unsafe fn slice<'a, T>(p: *const T, len: usize) -> Result<&'a [T], Failure> {
    match (p.is_null(), len) {
        (_, 0) => Ok(&[]),
        (true, _) => Err(bad("NULL pointer with a non-zero length")),
        _ => Ok(unsafe { std::slice::from_raw_parts(p, len) }),
    }
}

unsafe fn string<'a>(p: *const c_char) -> Result<&'a str, Failure> {
    if p.is_null() {
        return Err(bad("NULL string"));
    }
    unsafe { CStr::from_ptr(p) }.to_str().map_err(|_| bad("string is not UTF-8"))
}

unsafe fn give<T>(value: T, out: *mut *mut T) {
    unsafe { *out = Box::into_raw(Box::new(value)) };
}

unsafe fn take<T>(p: *mut T) -> Option<T> {
    (!p.is_null()).then(|| *unsafe { Box::from_raw(p) })
}

#[no_mangle]
pub extern "C" fn tvm_abi_version() -> u32 {
    1
}

#[no_mangle]
pub unsafe extern "C" fn tvm_string_free(s: *mut c_char) {
    if !s.is_null() {
        drop(unsafe { CString::from_raw(s) });
    }
}

#[no_mangle]
pub unsafe extern "C" fn tvm_bytes_free(bytes: *mut u8, len: usize) {
    if !bytes.is_null() {
        drop(unsafe { Box::from_raw(ptr::slice_from_raw_parts_mut(bytes, len)) });
    }
}

#[cfg(feature = "compiler")]
#[no_mangle]
pub unsafe extern "C" fn tvm_compile(
    src: *const c_char, len: usize, out: *mut *mut Module, err: *mut *mut c_char,
) -> Status {
    let r = (|| {
        if out.is_null() {
            return Err(bad("out is NULL"));
        }
        let src = std::str::from_utf8(unsafe { slice(src.cast(), len) }?)
            .map_err(|_| bad("source is not UTF-8"))?;
        truelisp::compile(src).map_err(|e| (E_COMPILE, e.to_string()))
    })();
    unsafe { finish(r, err, |m| give(m, out)) }
}

#[no_mangle]
pub unsafe extern "C" fn tvm_module_load(
    bytes: *const u8, len: usize, out: *mut *mut Module, err: *mut *mut c_char,
) -> Status {
    let r = (|| {
        if out.is_null() {
            return Err(bad("out is NULL"));
        }
        let m = Module::decode(unsafe { slice(bytes, len) }?)
            .map_err(|e| (E_BYTECODE, e.to_string()))?;
        verify(&m).map_err(|e| (E_BYTECODE, e.to_string()))?;
        Ok(m)
    })();
    unsafe { finish(r, err, |m| give(m, out)) }
}

#[no_mangle]
pub unsafe extern "C" fn tvm_module_save(m: *const Module, len: *mut usize) -> *mut u8 {
    let (Some(m), false) = (unsafe { m.as_ref() }, len.is_null()) else { return ptr::null_mut() };
    let bytes = m.encode().into_boxed_slice();
    unsafe { *len = bytes.len() };
    Box::into_raw(bytes).cast()
}

#[no_mangle]
pub unsafe extern "C" fn tvm_module_free(m: *mut Module) {
    drop(unsafe { take(m) });
}

#[no_mangle]
pub unsafe extern "C" fn tvm_module_export(m: *const Module, i: usize) -> *mut c_char {
    let Some(m) = (unsafe { m.as_ref() }) else { return ptr::null_mut() };
    // Names with a colon are guards made by the compiler.
    let mut public = m.funcs.iter().filter(|f| !f.sig.name.contains(':'));
    public.nth(i).map_or(ptr::null_mut(), |f| text(f.sig.to_string()))
}

#[no_mangle]
pub unsafe extern "C" fn tvm_module_import(m: *const Module, i: usize) -> *mut c_char {
    let m = unsafe { m.as_ref() };
    m.and_then(|m| m.hosts.get(i)).map_or(ptr::null_mut(), |s| text(s.to_string()))
}

#[no_mangle]
pub extern "C" fn tvm_host_new() -> *mut Host {
    Box::into_raw(Box::new(Host::new()))
}

#[no_mangle]
pub unsafe extern "C" fn tvm_host_grant(
    host: *mut Host, sig: *const c_char, f: Option<TvmHostFn>, user: *mut c_void,
    err: *mut *mut c_char,
) -> Status {
    let r = (|| {
        let host = unsafe { host.as_mut() }.ok_or_else(|| bad("host is NULL"))?;
        let f = f.ok_or_else(|| bad("function is NULL"))?;
        host.add(unsafe { string(sig) }?, move |args| {
            let mut result = 0;
            match unsafe { f(user, args.as_ptr(), args.len(), &mut result) } {
                0 => Ok(result),
                code => Err(format!("code {code}")),
            }
        })
        .map_err(|e| (E_ARGUMENT, e))
    })();
    unsafe { finish(r, err, |()| ()) }
}

#[no_mangle]
pub unsafe extern "C" fn tvm_host_grant_with(
    host: *mut Host, sig: *const c_char, f: Option<TvmHostFnWith>, user: *mut c_void,
    err: *mut *mut c_char,
) -> Status {
    let r = (|| {
        let host = unsafe { host.as_mut() }.ok_or_else(|| bad("host is NULL"))?;
        let f = f.ok_or_else(|| bad("function is NULL"))?;
        host.add_with(unsafe { string(sig) }?, move |args| {
            let mut copies = vec![Vec::new(); args.len()];
            let list: Vec<TvmArg> = args.iter().zip(&mut copies).map(|(a, copy)| match a {
                Value::Number(number) => TvmArg { kind: NUMBER, number: *number, data: ptr::null_mut(), len: 0 },
                Value::Array(view) => export(view, copy),
            }).collect();
            let mut result = 0;
            match unsafe { f(user, list.as_ptr(), list.len(), &mut result) } {
                0 => Ok(result),
                code => Err(format!("code {code}")),
            }
        })
        .map_err(|e| (E_ARGUMENT, e))
    })();
    unsafe { finish(r, err, |()| ()) }
}

#[no_mangle]
pub unsafe extern "C" fn tvm_host_free(host: *mut Host) {
    drop(unsafe { take(host) });
}

#[no_mangle]
pub extern "C" fn tvm_default_limits() -> TvmLimits {
    let Limits { fuel, stack, depth } = Limits::default();
    TvmLimits { fuel, stack, depth }
}

#[no_mangle]
pub unsafe extern "C" fn tvm_instance_new(
    m: *const Module, host: *mut Host, limits: *const TvmLimits, out: *mut *mut TvmInstance,
    err: *mut *mut c_char,
) -> Status {
    let host = unsafe { take(host) }.unwrap_or_default();
    let r = (|| {
        if out.is_null() {
            return Err(bad("out is NULL"));
        }
        let m = unsafe { m.as_ref() }.ok_or_else(|| bad("module is NULL"))?;
        let TvmLimits { fuel, stack, depth } =
            unsafe { limits.as_ref() }.copied().unwrap_or(tvm_default_limits());
        Instance::new(m.clone(), host, Limits { fuel, stack, depth }).map_err(|e| {
            let status = if matches!(e, LinkError::Verify(_)) { E_BYTECODE } else { E_LINK };
            (status, e.to_string())
        })
    })();
    let wrap = |vm| TvmInstance {
        busy: AtomicBool::new(false), vm: UnsafeCell::new(vm), result: UnsafeCell::default(),
    };
    unsafe { finish(r, err, |vm| give(wrap(vm), out)) }
}

/// The caller's array. Read and written through the pointer, without making a
/// slice: C may pass one array twice or give an unaligned address.
struct Lent {
    kind: i32,
    data: *mut c_void,
    len: usize,
}

/// Runs `$do` with `$T` standing for the element type of a kind.
macro_rules! with_element {
    ($kind:expr, $T:ident => $do:expr, else $other:expr) => {
        match $kind {
            1 => { type $T = bool; $do }
            2 => { type $T = i8; $do }
            3 => { type $T = u8; $do }
            4 => { type $T = i16; $do }
            5 => { type $T = u16; $do }
            6 => { type $T = i32; $do }
            7 => { type $T = u32; $do }
            8 => { type $T = i64; $do }
            _ => $other,
        }
    };
}

impl HostArray for Lent {
    fn length(&self) -> usize {
        self.len
    }
    fn range(&self) -> (i64, i64) {
        with_element!(self.kind, T => T::RANGE, else (0, 0))
    }
    fn read(&self, first: usize, out: &mut [i64]) {
        for (i, o) in out.iter_mut().enumerate() {
            // SAFETY: `tvm_call_with` requires `len` readable elements.
            *o = unsafe {
                match self.kind {
                    // A byte that is neither 0 nor 1 must not become a Rust bool.
                    1 => self.data.cast::<u8>().add(first + i).read() as i64,
                    kind => with_element!(kind, T => self.data.cast::<T>().add(first + i).read_unaligned().get(), else 0),
                }
            };
        }
    }
    fn write(&mut self, first: usize, values: &[i64]) {
        for (i, &v) in values.iter().enumerate() {
            // SAFETY: as in `read`, and writable if the script changes the array.
            unsafe {
                with_element!(self.kind, T => self.data.cast::<T>().add(first + i).write_unaligned(T::new(v)), else ())
            }
        }
    }
}

#[repr(C)]
pub struct TvmArg {
    kind: i32,
    number: i64,
    data: *mut c_void,
    len: usize,
}

const NUMBER: i32 = 0;
const LAST_KIND: i32 = 8;

/// Copies a script's array to `memory` as an array of the smallest C type that
/// holds its elements. Slots of 8 bytes are aligned well enough for any of them.
fn export(view: &View, memory: &mut Vec<i64>) -> TvmArg {
    let (lo, hi) = view.range();
    let holds = |kind: &i32| {
        let (least, most) = with_element!(*kind, T => T::RANGE, else (0, 0));
        // For numbers that are never negative, an unsigned type.
        least <= lo && hi <= most && (lo < 0 || least == 0)
    };
    let kind = if view.holds_bools() { 1 } else { (2..LAST_KIND).find(holds).unwrap_or(LAST_KIND) };
    let size = with_element!(kind, T => std::mem::size_of::<T>(), else 8);
    memory.clear();
    memory.resize((view.len() * size).div_ceil(8), 0);
    let mut to = Lent { kind, data: memory.as_mut_ptr().cast(), len: view.len() };
    view.iter().enumerate().for_each(|(i, v)| to.write(i, &[v]));
    TvmArg { kind, number: 0, data: to.data, len: to.len }
}

unsafe fn call(
    vm: *mut TvmInstance, name: *const c_char, result: *mut i64, err: *mut *mut c_char,
    run: impl FnOnce(&mut Instance, &str) -> Result<Result<i64, Trap>, Failure>,
) -> Status {
    let r = (|| {
        let vm = unsafe { vm.as_ref() }.ok_or_else(|| bad("instance is NULL"))?;
        let name = unsafe { string(name) }?;
        if vm.busy.swap(true, Ordering::Acquire) {
            return Err((E_BUSY, "the instance is already running".into()));
        }
        // SAFETY: `busy` was false, so no other reference to the VM exists.
        let r = run(unsafe { &mut *vm.vm.get() }, name);
        vm.busy.store(false, Ordering::Release);
        r?.map_err(|t| {
            let status = match t {
                Trap::OutOfFuel => TRAP_FUEL,
                Trap::StackOverflow => TRAP_STACK,
                Trap::DivideByZero => TRAP_DIVISION,
                Trap::OutOfRange { .. } => TRAP_RANGE,
                Trap::Requires(_) => TRAP_REQUIRES,
                Trap::Host(_) => TRAP_HOST,
                Trap::NoSuchFunction(_) => E_NO_FUNCTION,
                Trap::WrongArgCount { .. } => E_ARG_COUNT,
                Trap::WrongArg { .. } => E_ARGUMENT,
            };
            (status, t.to_string())
        })
    })();
    let write = |v| {
        if !result.is_null() {
            unsafe { *result = v };
        }
    };
    unsafe { finish(r, err, write) }
}

#[no_mangle]
pub unsafe extern "C" fn tvm_call(
    vm: *mut TvmInstance, name: *const c_char, args: *const i64, nargs: usize, result: *mut i64,
    err: *mut *mut c_char,
) -> Status {
    let run = |vm: &mut Instance, name: &str| Ok(vm.call(name, unsafe { slice(args, nargs) }?));
    unsafe { call(vm, name, result, err, run) }
}

#[no_mangle]
pub unsafe extern "C" fn tvm_call_with(
    vm: *mut TvmInstance, name: *const c_char, args: *const TvmArg, nargs: usize, result: *mut i64,
    err: *mut *mut c_char,
) -> Status {
    let run = |vm: &mut Instance, name: &str| {
        let mut list = Vec::with_capacity(nargs);
        for a in unsafe { slice(args, nargs) }? {
            list.push(match a.kind {
                NUMBER => Arg::Number(a.number),
                kind @ 1..=LAST_KIND if a.len == 0 || !a.data.is_null() => {
                    Arg::Array(Box::new(Lent { kind, data: a.data, len: a.len }))
                }
                1..=LAST_KIND => return Err(bad("an array has a length but its data is NULL")),
                _ => return Err(bad("unknown kind of argument")),
            });
        }
        Ok(vm.call_with(name, list))
    };
    unsafe { call(vm, name, result, err, run) }
}

#[no_mangle]
pub unsafe extern "C" fn tvm_result(vm: *const TvmInstance, out: *mut TvmArg) {
    let mut found = TvmArg { kind: NUMBER, number: 0, data: ptr::null_mut(), len: 0 };
    if let Some(vm) = unsafe { vm.as_ref() } {
        if !vm.busy.swap(true, Ordering::Acquire) {
            // SAFETY: `busy` was false, so no other reference to either exists.
            found = export(&unsafe { &*vm.vm.get() }.result(), unsafe { &mut *vm.result.get() });
            vm.busy.store(false, Ordering::Release);
        }
    }
    if !out.is_null() {
        unsafe { *out = found };
    }
}

#[no_mangle]
pub unsafe extern "C" fn tvm_fuel_used(vm: *const TvmInstance) -> u64 {
    match unsafe { vm.as_ref() } {
        // SAFETY: not running, so nothing is changing the VM.
        Some(vm) if !vm.busy.load(Ordering::Acquire) => unsafe { &*vm.vm.get() }.fuel_used(),
        _ => 0,
    }
}

#[no_mangle]
pub unsafe extern "C" fn tvm_instance_free(vm: *mut TvmInstance) {
    drop(unsafe { take(vm) });
}
