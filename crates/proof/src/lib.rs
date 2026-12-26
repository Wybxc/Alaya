//! Host-side elaboration and search. The Lean process receives immutable
//! program input and an independent, replaceable set of solver answers.
#![forbid(unsafe_code)]

mod ir;
pub use ir::*;
pub use svr_proof_macros::module;

#[derive(Debug, Clone, Copy)]
pub struct Source {
    pub text: &'static str,
    pub module: &'static str,
    pub file: &'static str,
}
mod branches;
mod calls;
mod functions;
mod logic;
mod lower;
mod signature;
mod statements;
pub use lower::elaborate;
mod search;
pub use search::*;
mod interface;
pub use interface::*;
mod cache;
pub use cache::*;

mod evidence;
pub use evidence::{ProofExpr, parse_proofs, print_proofs};
