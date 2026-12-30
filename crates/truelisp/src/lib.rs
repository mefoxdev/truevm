//! TrueLiSP compiler: source text to a verified-loadable TrueVM module.
#![forbid(unsafe_code)]

mod compile;
mod prove;
pub mod reader;
mod types;

use std::fmt;

pub use compile::{compile, compile_watched, Watch, MAIN};
pub use types::Ty;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Pos {
    pub line: u32,
    pub col: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    pub pos: Pos,
    pub msg: String,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}:{}: {}", self.pos.line, self.pos.col, self.msg)
    }
}

pub(crate) fn err<T>(pos: Pos, msg: impl Into<String>) -> Result<T, Error> {
    Err(Error { pos, msg: msg.into() })
}
