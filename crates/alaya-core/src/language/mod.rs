//! Host-side elaboration and search. The Lean process receives immutable
//! program input and an independent, replaceable set of solver answers.

mod ir;
pub use ir::*;

#[derive(Debug, Clone, Copy)]
pub struct Source {
    pub text: &'static str,
    pub module: &'static str,
    pub file: &'static str,
    pub definitions: &'static [crate::math::DefinitionFactory],
}
mod associated;
pub use associated::Associated;
mod branches;
mod calls;
mod functions;
use crate::logic;
pub use crate::math::{CompositionRule, Constructor, Cover, Family, Profile, Site};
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

pub mod inline;
