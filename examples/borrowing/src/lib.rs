#![deny(unsafe_op_in_unsafe_fn)]

mod client;
mod first;
#[cfg(feature = "raw")]
mod raw;
#[cfg(not(feature = "raw"))]
mod safe;
mod scoped;

pub use client::increase_max;
pub use first::first;
#[cfg(feature = "raw")]
pub use raw::larger_mut;
#[cfg(not(feature = "raw"))]
pub use safe::larger_mut;
pub use scoped::bump_twice;
