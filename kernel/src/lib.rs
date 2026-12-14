//! Lean 4 kernel replay, independent of Lean's runtime.
//! Input decoding and the trusted environment for a check are kept separate.
#![forbid(unsafe_code)]

use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    Invalid(String),
    Unsupported(String),
    Internal(String),
}
impl Error {
    pub fn invalid(s: impl Into<String>) -> Self { Self::Invalid(s.into()) }
    pub fn unsupported(s: impl Into<String>) -> Self { Self::Unsupported(s.into()) }
    pub fn at(self, s: impl fmt::Display) -> Self {
        match self {
            Self::Invalid(m) => Self::Invalid(format!("{s}: {m}")),
            Self::Unsupported(m) => Self::Unsupported(format!("{s}: {m}")),
            Self::Internal(m) => Self::Internal(format!("{s}: {m}")),
        }
    }
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::Invalid(m) => write!(f, "invalid: {m}"),
            Self::Unsupported(m) => write!(f, "incomplete: {m}"),
            Self::Internal(m) => write!(f, "internal: {m}"),
        }
    }
}
impl std::error::Error for Error {}
type R<T> = Result<T, Error>;

macro_rules! invalid { ($($arg:tt)*) => { return Err(crate::Error::Invalid(format!($($arg)*))) } }
macro_rules! require { ($e:expr,$($arg:tt)*) => { if !$e { invalid!($($arg)*) } } }

mod check;
mod input;
mod level;
mod syntax;
pub use syntax::Program;
