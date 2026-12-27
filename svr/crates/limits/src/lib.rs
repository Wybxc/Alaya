#![forbid(unsafe_code)]

mod implementation;
pub use implementation::maximum;

#[cfg(feature = "proofs")]
pub mod verification;
