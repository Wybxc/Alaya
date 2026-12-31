//! Build untrusted Alaya claims and proof proposals. Lean checks the proposals.
//!
//! The optional syntax layer resolves expressions in definitions, goals and
//! proofs against the same catalog. Descriptor factories return errors for
//! ill-typed mathematics even when the enclosing Rust parses successfully.
//!
//! Run `cargo alaya` to check Rust functions and proof modules selected by
//! Cargo. Contracts and inline `proof!` blocks are optional. Use
//! `cargo alaya inspect --lib` to see the selected bodies, loan facts,
//! proof sites and declarations before invoking Lean.
#![forbid(unsafe_code)]

// Allow the same attribute expansions in the built-in model instances.
#[cfg(feature = "spec")]
extern crate self as alaya;

#[cfg(feature = "syntax")]
pub use alaya_elab::math;
pub use alaya_ir::*;
pub use alaya_search::*;

#[cfg(feature = "language")]
pub mod language {
    pub use alaya_elab::language::*;
    pub use alaya_search::{Activity, Cache, DefaultSolver, cached_search};
}
#[cfg(feature = "language")]
pub use alaya_macros::module;
#[cfg(feature = "syntax")]
pub use alaya_macros::{goal, logic, proof};

#[cfg(all(feature = "spec", feature = "language"))]
pub use alaya_macros::spatial;
#[cfg(feature = "spec")]
pub mod spec;
#[cfg(feature = "spec")]
pub use alaya_macros::{
    decreases, ensures, invariant, may_unwind, model, predicate, requires, specialize, total, using,
};
