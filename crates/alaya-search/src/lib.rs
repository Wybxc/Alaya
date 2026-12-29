//! Untrusted evidence producers. All suggestions, including cache hits,
//! must pass independent replay in Lean.
#![forbid(unsafe_code)]

use alaya_ir::*;
mod cache;
mod matching;
mod search;
mod simplify;
mod tactic;
pub use cache::*;
pub use search::*;
pub use simplify::*;
pub use tactic::*;
