//! TrueVM: a small register VM for untrusted code.
//!
//! The VM never trusts the compiler. A module can only be run after
//! `verify` accepts it, and values are re-checked wherever they cross
//! the host boundary.
#![forbid(unsafe_code)]

mod bytecode;
mod arena;
mod interp;
mod lend;
mod record;
mod verify;

pub use bytecode::{ArrayRef, Code, DecodeError, Elem, Func, Module, Op, Sig, Type};
pub use record::{Count, Field, Item, Struct};
pub use lend::{Arg, Element, HostArray, Value, View};
pub use interp::{Host, Instance, Limits, LinkError, Trap};
pub use verify::{verify, VerifyError};
