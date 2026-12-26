#![forbid(unsafe_code)]
include!("core.rs");
include!("reasoning.rs");
include!("stlc.rs");
include!("simplification.rs");
include!("smart_add.rs");
include!("substitution_law.rs");
// Replay the explicit proof and the search comparison in separate books.
mod universal {
    include!("simplify_law.rs");
}
pub use universal::simplification as simplify_law;
include!("trees.rs");
include!("evidence.rs");
include!("witness.rs");
include!("composition.rs");
include!("functions.rs");
include!("calculations.rs");
include!("structural.rs");
include!("induction.rs");
include!("nesting.rs");
// These STLC books publish the same logical identities in separate runs.
mod explicit {
    include!("typing.rs");
}
pub use explicit::lambda as typing;
mod congruence {
    include!("transport.rs");
}
pub use congruence::lambda as transport;
