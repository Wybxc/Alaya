#![forbid(unsafe_code)]
include!("smart_add.rs");
include!("simplify_law.rs");
include!("substitution_law.rs");
include!("trees.rs");

// Check two independent derivations of the same typing judgments.
pub mod casts {
    include!("typing.rs");
}
pub mod transport {
    include!("transport.rs");
}
