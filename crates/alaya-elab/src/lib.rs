//! Deterministic elaboration of author input. Open goals are sent to
//! solvers by callers, never solved by this crate.
#![forbid(unsafe_code)]

pub use alaya_ir::*;
#[cfg(feature = "language")]
pub mod language;
mod logic;
pub mod math;
