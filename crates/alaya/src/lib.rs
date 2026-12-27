//! Build untrusted Alaya claims and proof proposals. Lean checks the proposals.
//!
//! The optional syntax layer resolves expressions in definitions, goals and
//! proofs against the same catalog. Descriptor factories return errors for
//! ill-typed mathematics even when the enclosing Rust parses successfully.
//!
//! Run `cargo alaya` from the package containing the proofs. Cargo selects
//! the targets and features just as it does for `cargo check`. Use
//! `cargo alaya inspect --lib` to see the active proof modules, mathematical
//! definitions and model declarations before invoking Lean.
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

// Allow the same attribute expansions in the built-in model instances.
#[cfg(feature = "spec")]
extern crate self as alaya;

pub use alaya_core::*;
#[cfg(feature = "language")]
pub use alaya_macros::module;
#[cfg(feature = "syntax")]
pub use alaya_macros::{goal, logic};

#[cfg(feature = "spec")]
pub mod spec;
#[cfg(feature = "spec")]
pub use alaya_macros::{model, predicate, spec};
