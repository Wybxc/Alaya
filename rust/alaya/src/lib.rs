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
//! use alaya::theorem;
//! #[theorem]
//! fn mixed(x: Int, y: Nat) -> Prop { x == y }
//! ```
//!
//! ```compile_fail
//! use alaya::theorem;
//! #[theorem]
//! #[ensures(xs == xs)]
//! fn circular<A>(xs: List<A>) {
//!     match xs {
//!         Nil => {}
//!         Cons(_, tail) => circular(xs),
//!     }
//! }
//! ```
//!
//! ```compile_fail
//! use alaya::theorem;
//! #[theorem]
//! #[ensures(xs == xs)]
//! fn incomplete<A>(xs: List<A>) {
//!     match xs { Nil => {} }
//! }
//! ```
#![forbid(unsafe_code)]

#[macro_use]
mod codec;
mod catalog;
mod matching;
mod proof;
mod simplify;
mod syntax;
mod tactic;

pub use alaya_macros::{logic, theorem};
pub use catalog::*;
pub use proof::*;
pub use simplify::*;
pub use syntax::*;
pub use tactic::*;

pub type Result<T> = std::result::Result<T, String>;
