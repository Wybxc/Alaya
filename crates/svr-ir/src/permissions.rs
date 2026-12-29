//! Borrow checker facts are indexed by the original MIR location.
//! A terminator occupies the position immediately after the statements.
use serde::{Deserialize, Serialize};

pub type Point = [usize; 2];

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Loan {
    pub id: usize,
    pub region: usize,
    pub issued: Point,
    pub activation: Option<Point>,
    pub ends: Vec<Point>,
}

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
