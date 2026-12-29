//! Typed terms, proof programs and evidence shared by front ends and
//! producers. No Rust parsing, solver or program semantics is required.
#![forbid(unsafe_code)]

#[macro_use]
mod codec;
pub mod archive;
mod catalog;
mod declaration;
mod expr;
pub mod program;
mod proof;
pub mod requests;
pub mod source;
mod syntax;
pub use catalog::*;
pub use declaration::*;
pub use expr::*;
pub use proof::*;
pub use syntax::*;

pub type Result<T> = std::result::Result<T, String>;
pub const BETA_FUEL: usize = 4096;
