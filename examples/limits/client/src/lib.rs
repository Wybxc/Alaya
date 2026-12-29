#![forbid(unsafe_code)]

mod consumer;
pub use consumer::three;

#[cfg(feature = "proofs")]
include!("proofs.rs");
