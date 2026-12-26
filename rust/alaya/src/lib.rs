//! Build untrusted Alaya claims and proof proposals. Lean checks the proposals.
#![forbid(unsafe_code)]

#[macro_use]
mod codec;
mod catalog;
mod matching;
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
