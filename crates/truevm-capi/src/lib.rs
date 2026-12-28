//! C API for TrueVM. `include/truevm.h` is the documentation; this file only
//! translates. All `unsafe` in the project lives here.
#![deny(unsafe_op_in_unsafe_fn)]
#![allow(clippy::missing_safety_doc)] // the contracts are in the header

use std::cell::UnsafeCell;
use std::ffi::{c_char, c_void, CStr, CString};
use std::ptr;
use std::sync::atomic::{AtomicBool, Ordering};
use truevm::{verify, Host, Instance, Limits, LinkError, Module, Trap};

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
    let wrap = |vm| TvmInstance { busy: AtomicBool::new(false), vm: UnsafeCell::new(vm) };
    unsafe { finish(r, err, |vm| give(wrap(vm), out)) }
}

#[no_mangle]
pub unsafe extern "C" fn tvm_call(
    vm: *mut TvmInstance, name: *const c_char, args: *const i64, nargs: usize, result: *mut i64,
    err: *mut *mut c_char,
) -> Status {
    let r = (|| {
        let vm = unsafe { vm.as_ref() }.ok_or_else(|| bad("instance is NULL"))?;
        let (name, args) = unsafe { (string(name)?, slice(args, nargs)?) };
        if vm.busy.swap(true, Ordering::Acquire) {
            return Err((E_BUSY, "the instance is already running".into()));
        }
        // SAFETY: `busy` was false, so no other reference to the VM exists.
        let r = unsafe { &mut *vm.vm.get() }.call(name, args);
        vm.busy.store(false, Ordering::Release);
        r.map_err(|t| {
            let status = match t {
                Trap::OutOfFuel => TRAP_FUEL,
                Trap::StackOverflow => TRAP_STACK,
                Trap::DivideByZero => TRAP_DIVISION,
                Trap::OutOfRange { .. } => TRAP_RANGE,
                Trap::Requires(_) => TRAP_REQUIRES,
                Trap::Host(_) => TRAP_HOST,
                Trap::NoSuchFunction(_) => E_NO_FUNCTION,
                Trap::WrongArgCount { .. } => E_ARG_COUNT,
                Trap::NeedsArray(_) => E_ARGUMENT,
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
