//! Proof programs using only the public Alaya API.
#![forbid(unsafe_code)]
pub mod arithmetic;
pub mod collections;
pub mod context;
pub mod expressions;
mod handwritten;
pub mod lists;
pub mod simplifier;
pub mod styles;
pub mod surface;

// Compile the complete programs in the user guide as part of cargo test.
#[cfg(doctest)]
#[doc = include_str!("../../../../docs/rust.md")]
mod guide {}
