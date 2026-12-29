//! Executable syntax. A terminator occupies the position after the last
//! statement in its block. Proof scripts and region facts live in annotations.
use crate::extraction::DefinitionId;
use serde::{Deserialize, Serialize};

pub type Point = [usize; 2];

/// Reference local, first input slot, number of cells.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Root(pub usize, pub usize, pub usize);

alaya_ir::tagged! {
    pub enum Indirect {
        "deref" => Deref(local: usize, offset: usize),
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Place {
    Slot(usize),
    Indirect(Indirect),
}

alaya_ir::tagged! {
    /// Values computed by a Rust instruction. No logical connectives or ghost calls.
    pub enum Operand {
        "int" => Int(value: String),
        "slot" => Slot(index: usize),
        "deref" => Deref(local: usize, offset: usize),
        "add" => Add(a: Box<Operand>, b: Box<Operand>),
        "sub" => Sub(a: Box<Operand>, b: Box<Operand>),
        "mul" => Mul(a: Box<Operand>, b: Box<Operand>),
        "eq" => Eq(a: Box<Operand>, b: Box<Operand>),
        "ne" => Ne(a: Box<Operand>, b: Box<Operand>),
        "lt" => Lt(a: Box<Operand>, b: Box<Operand>),
        "le" => Le(a: Box<Operand>, b: Box<Operand>),
        "and" => And(a: Box<Operand>, b: Box<Operand>),
        "or" => Or(a: Box<Operand>, b: Box<Operand>),
    }
}

pub fn number(value: impl std::fmt::Display) -> Operand {
    Operand::Int(value.to_string())
}

alaya_ir::tagged! {
    pub enum Constant {
        "int" => Int(value: String),
    }
}

alaya_ir::tagged! {
    /// Stack storage for a flattened value or a reference register.
    pub enum Local {
        "slots" => Slots(base: usize, width: usize),
        "pointer" => Pointer(holder: usize),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Arithmetic {
    Add,
    Sub,
    Mul,
}

alaya_ir::tagged! {
    pub enum Statement {
        "live" => StorageLive(local: Local),
        "dead" => StorageDead(local: Local),
        "nop" => Nop,
        "assign" => Assign(destination: Place, values: Vec<Operand>),
        "arithmetic" => Arithmetic(destination: Place, op: Arithmetic, lhs: Operand, rhs: Operand, with_overflow: bool),
        "raw" => Raw(local: usize, from: Place),
        "recover" => Recover(source: usize, destination: usize),
        "borrow" => Borrow(loan: usize, local: usize, from: Place, width: usize),
        "transfer" => Transfer(source: usize, destination: usize),
        "marker" => Marker(index: usize),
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
    Scalar(Operand),
    Loan(LoanArgument),
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Destination {
    Place(Place),
    Loan(LoanResult),
}

/// Index in the current caller's ordered import table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(transparent)]
pub struct ImportSlot(pub usize);

alaya_ir::tagged! {
    pub enum Terminator<Callee> {
        "return" => Return,
        "unreachable" => Unreachable,
        "goto" => Goto(target: usize),
        "assert" => Assert(test: Operand, target: usize),
        "switch" => Switch(key: Operand, cases: Vec<(Constant, usize)>, otherwise: usize),
        "call" => Call(callee: Callee, arguments: Vec<Argument>, dest: Destination, next: usize),
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Block<Callee> {
    pub statements: Vec<Statement>,
    pub terminator: Terminator<Callee>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Body<Callee> {
    pub blocks: Vec<Block<Callee>>,
    pub roots: Vec<Root>,
    pub returns_ref: bool,
}

pub type ExtractedBody = Body<DefinitionId>;
pub type LinkedBody = Body<ImportSlot>;

impl<Callee> Body<Callee> {
    pub fn calls(&self) -> impl Iterator<Item = &Callee> {
        self.blocks
            .iter()
            .filter_map(|block| match &block.terminator {
                Terminator::Call(callee, ..) => Some(callee),
                _ => None,
            })
    }

    /// Rebuild only call targets. Locations, operands and control flow stay fixed.
    pub fn try_map_calls<T, E>(
        self,
        mut resolve: impl FnMut(Callee) -> Result<T, E>,
    ) -> Result<Body<T>, E> {
        use Terminator::*;
        let mut blocks = Vec::with_capacity(self.blocks.len());
        for block in self.blocks {
            let terminator = match block.terminator {
                Return => Return,
                Unreachable => Unreachable,
                Goto(to) => Goto(to),
                Assert(test, to) => Assert(test, to),
                Switch(key, cases, to) => Switch(key, cases, to),
                Call(callee, args, dest, to) => Call(resolve(callee)?, args, dest, to),
            };
            blocks.push(Block {
                statements: block.statements,
                terminator,
            });
        }
        Ok(Body {
            blocks,
            roots: self.roots,
            returns_ref: self.returns_ref,
        })
    }
}
