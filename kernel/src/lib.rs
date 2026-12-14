//! Lean 4 kernel replay, independent of Lean's runtime.
//! Input decoding and the trusted environment for a check are kept separate.
#![forbid(unsafe_code)]

use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Error(Box<(ErrorKind, String)>);
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ErrorKind {
    Invalid,
    Unsupported,
    Internal,
}

impl Error {
    #[cold]
    pub fn invalid(s: impl Into<String>) -> Self {
        Self(Box::new((ErrorKind::Invalid, s.into())))
    }
    #[cold]
    pub fn unsupported(s: impl Into<String>) -> Self {
        Self(Box::new((ErrorKind::Unsupported, s.into())))
    }
    #[cold]
    pub fn internal(s: impl Into<String>) -> Self {
        Self(Box::new((ErrorKind::Internal, s.into())))
    }
    pub fn kind(&self) -> ErrorKind {
        self.0.0
    }
    #[cold]
    pub fn at(mut self, s: impl fmt::Display) -> Self {
        self.0.1 = format!("{s}: {}", self.0.1);
        self
    }
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let state = match self.kind() {
            ErrorKind::Invalid => "invalid",
            ErrorKind::Unsupported => "incomplete",
            ErrorKind::Internal => "internal",
        };
        write!(f, "{state}: {}", self.0.1)
    }
}
impl std::error::Error for Error {}
type R<T> = Result<T, Error>;

macro_rules! invalid { ($($arg:tt)*) => { return Err(crate::Error::invalid(format!($($arg)*))) } }
macro_rules! require { ($e:expr,$($arg:tt)*) => { if !$e { invalid!($($arg)*) } } }

mod check;
mod input;
mod level;
mod literal;
mod prelude;
mod syntax;
pub use check::WorkerSpan;
pub use syntax::Program;

#[cfg(feature = "worker")]
pub use input::wire::{replay_worker, replay_worker_with_literals};
