//! Pure logic and evidence. This crate is independent of Rust program
//! semantics, source attributes, Cargo and the compiler driver.
#![forbid(unsafe_code)]

#[macro_use]
mod codec;
mod catalog;
#[cfg(feature = "language")]
pub mod language;
#[cfg(feature = "syntax")]
mod logic;
mod matching;
#[cfg(feature = "syntax")]
pub mod math;
mod proof;
mod simplify;
mod syntax;
mod tactic;

pub use catalog::*;
pub use proof::*;
pub use simplify::*;
pub use syntax::*;
pub use tactic::*;

pub type Result<T> = std::result::Result<T, String>;
