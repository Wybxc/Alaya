//! Build untrusted Alaya claims and proof proposals. Lean checks the proposals.
//!
//! The optional syntax layer resolves expressions in definitions, goals and
//! proofs against the same catalog. Descriptor factories return errors for
//! ill-typed mathematics even when the enclosing Rust parses successfully.
//!
//! ```
//! # #[cfg(feature = "syntax")]
//! # {
//! use alaya::goal;
//! #[goal]
//! fn mixed(x: Int, y: Nat) -> Prop { x == y }
//! assert!(mixed().is_err());
//! # }
//! ```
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
#[cfg(feature = "language")]
pub use alaya_macros::module;
mod proof;
mod simplify;
mod syntax;
mod tactic;

#[cfg(feature = "syntax")]
pub use alaya_macros::{goal, logic};
pub use catalog::*;
pub use proof::*;
pub use simplify::*;
pub use syntax::*;
pub use tactic::*;

pub type Result<T> = std::result::Result<T, String>;
