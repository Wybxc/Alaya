//! Program data exchanged between compiler adapters, linkers and the
//! independent Lean reader. These types carry no verification authority.
#![forbid(unsafe_code)]

pub mod annotation;
pub mod certificate;
pub mod cfg;
pub mod contract;
pub mod extraction;
pub mod linking;
pub mod permissions;
pub mod types;
pub mod wire;
