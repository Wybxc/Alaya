//! Elaborate proof modules and explicit evidence against a selected catalog.

pub use alaya_ir::{program::*, requests::*};

#[derive(Debug, Clone, Copy)]
pub struct Source {
    pub text: &'static str,
    pub module: &'static str,
    pub file: &'static str,
    pub definitions: &'static [crate::math::DefinitionFactory],
}
mod associated;
pub use alaya_ir::source::Associated;
pub use associated::{elaborate_associated, required_law};
mod branches;
mod calls;
mod functions;
use crate::logic;
pub use crate::math::{CompositionRule, Constructor, Cover, Family, Profile};
mod lower;
mod notation;
pub mod resolution;
mod signature;
mod statements;
pub use lower::{elaborate, elaborate_module};
mod interface;
pub use interface::*;

mod evidence;
pub use evidence::{parse_proofs, print_proofs};

pub mod inline;
