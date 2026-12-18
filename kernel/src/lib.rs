//! Lean 4 kernel replay, independent of Lean's runtime.
//! Input decoding and the trusted environment for a check are kept separate.
#![forbid(unsafe_code)]

use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Error(Box<Diagnostic>);
#[derive(Debug, Clone, PartialEq, Eq)]
struct Diagnostic {
    kind: ErrorKind,
    message: String,
    replay_limit: bool,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ErrorKind {
    Invalid,
    Unsupported,
    Internal,
}

impl Error {
    #[cold]
    fn new(kind: ErrorKind, message: impl Into<String>) -> Self {
        Self(Box::new(Diagnostic {
            kind,
            message: message.into(),
            replay_limit: false,
        }))
    }
    #[cold]
    pub fn invalid(s: impl Into<String>) -> Self {
        Self::new(ErrorKind::Invalid, s)
    }
    #[cold]
    pub fn unsupported(s: impl Into<String>) -> Self {
        Self::new(ErrorKind::Unsupported, s)
    }
    #[cold]
    pub(crate) fn replay_limit(s: impl Into<String>) -> Self {
        let mut error = Self::unsupported(s);
        error.0.replay_limit = true;
        error
    }
    /// The checker exhausted a conversion limit while checking a declaration.
    /// Configuration, transport and resource failures never set this flag.
    pub fn is_replay_limit(&self) -> bool {
        self.0.replay_limit
    }
    #[cold]
    pub fn internal(s: impl Into<String>) -> Self {
        Self::new(ErrorKind::Internal, s)
    }
    pub fn kind(&self) -> ErrorKind {
        self.0.kind
    }
    #[cold]
    pub fn at(mut self, s: impl fmt::Display) -> Self {
        self.0.message = format!("{s}: {}", self.0.message);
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
        write!(f, "{state}: {}", self.0.message)
    }
}
impl std::error::Error for Error {}

#[test]
fn only_a_checker_limit_may_request_another_replay() {
    let message = "checker recursion depth";
    let limit = Error::replay_limit(message).at("declaration");
    assert_eq!(limit.kind(), ErrorKind::Unsupported);
    assert!(limit.is_replay_limit());
    for e in [
        Error::invalid(message),
        Error::unsupported(message),
        Error::internal(message),
    ] {
        assert!(!e.at("declaration").is_replay_limit());
    }
}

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
