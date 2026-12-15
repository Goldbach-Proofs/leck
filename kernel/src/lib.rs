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

#[cfg(feature = "fuzz-hooks")]
pub mod fuzz {
    /// Runtime options for structured differential fuzzing and GC stress testing.
    /// Completely compiled out unless the `fuzz-hooks` Cargo feature is enabled.
    #[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
    pub struct Config {
        /// Skip `compute.rs` (`Check::compute` and `Check::separated`) and force ordinary conversion.
        pub disable_compute: bool,
        /// Override the scalar machine's cell GC threshold and growth step.
        pub gc_threshold: Option<usize>,
        /// Override the scalar machine's big-integer byte GC target.
        pub gc_byte_target: Option<usize>,
        /// Also exercise large-heap GC, deferred projection and `fields_for` paths on small heaps.
        pub force_large_heap_paths: bool,
    }

    /// Observability counters recorded while checking a program under `fuzz-hooks`.
    #[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
    pub struct Stats {
        pub compute_calls: u64,
        pub compute_hits: u64,
        pub separated_calls: u64,
        pub separated_hits: u64,
        pub gc_collections: u64,
    }
}
