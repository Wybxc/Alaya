//! Build untrusted Alaya claims and proof proposals. Lean checks the proposals.
//!
//! ## Compile-time diagnostics for unsupported input. These examples are expected
//! to fail at the indicated parameter, expression or recursive use.
//!
//! ```compile_fail
//! use alaya::logic;
//! #[logic]
//! fn accidental_machine_integer(n: i64) -> Int { n }
//! ```
//!
//! ```compile_fail
//! use alaya::goal;
//! #[goal]
//! fn mixed(x: Int, y: Nat) -> Prop { x == y }
//! ```
#![forbid(unsafe_code)]

#[macro_use]
mod codec;
mod catalog;
#[cfg(feature = "language")]
pub mod language;
mod matching;
#[cfg(feature = "language")]
pub use alaya_macros::module;
mod proof;
mod simplify;
mod syntax;
mod tactic;

pub use alaya_macros::{goal, logic};
pub use catalog::*;
pub use proof::*;
pub use simplify::*;
pub use syntax::*;
pub use tactic::*;

pub type Result<T> = std::result::Result<T, String>;
