use crate::{
    permissions::{Loan, Place, Root},
    types::Expr,
};
use serde::{Deserialize, Serialize};

alaya_ir::tagged! {
    pub enum Statement {
        "nop" => Nop,
        "assign" => Assign(destination: Place, values: Vec<Expr>),
        "raw" => Raw(local: usize, from: Place),
        "recover" => Recover(source: usize, destination: usize),
        "borrow" => Borrow(loan: usize, local: usize, from: Place, width: usize),
        "transfer" => Transfer(source: usize, destination: usize),
        "marker" => Marker(index: usize, visible: Vec<Place>),
    }
}

alaya_ir::tagged! {
    pub enum LoanArgument {
        "mut" => Mutable(local: usize, width: usize),
    }
}

alaya_ir::tagged! {
    pub enum LoanResult {
        "ref" => Reference(local: usize),
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Argument {
    Scalar(Expr),
    Loan(LoanArgument),
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Destination {
    Place(Place),
    Loan(LoanResult),
}

/// Only the linker can replace compiler identities with local slots.
/// The exact compiler identity is retained in the link environment.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Callee {
    Definition(String),
    Slot(usize),
}

alaya_ir::tagged! {
    pub enum Terminator {
        "return" => Return,
        "unreachable" => Unreachable,
        "goto" => Goto(target: usize),
        "assert" => Assert(test: Expr, target: usize),
        "switch" => Switch(key: Expr, cases: Vec<(Expr, usize)>, otherwise: usize),
        "call" => Call(callee: Callee, arguments: Vec<Argument>, dest: Destination, next: usize),
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Block {
    pub statements: Vec<Statement>,
    pub terminator: Terminator,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Body {
    pub blocks: Vec<Block>,
    pub loans: Vec<Loan>,
    pub roots: Vec<Root>,
    pub returns_ref: bool,
}

impl Body {
    pub fn calls_mut(&mut self) -> impl Iterator<Item = &mut Callee> {
        self.blocks
            .iter_mut()
            .filter_map(|block| match &mut block.terminator {
                Terminator::Call(callee, ..) => Some(callee),
                _ => None,
            })
    }
}
