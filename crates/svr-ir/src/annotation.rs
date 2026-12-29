//! Proof inputs are indexed by the original MIR location. A proof can
//! read an operand only after the verifier checks its visibility and access.
use crate::{
    cfg::{Place, Point},
    contract::Scalar,
};
use alaya_ir::program::Law;
use serde::{Deserialize, Serialize};

/// A rustc loan and the program points selected by region inference.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Loan {
    pub id: usize,
    pub region: usize,
    pub issued: Point,
    pub activation: Option<Point>,
    pub ends: Vec<Point>,
}

/// Owner, theorem name, mathematical arguments and optional expected law.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LogicalApplication<A = Law>(pub String, pub String, pub Vec<Scalar>, pub Option<A>);

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Mode {
    Auto,
    Hole,
}

alaya_ir::tagged! {
    /// Mathematical expressions over the places visible at a proof marker.
    /// Arithmetic in a proof uses unbounded integers.
    pub enum ProofTerm {
        "int" => Int(value: String),
        "slot" => Slot(index: usize),
        "deref" => Deref(local: usize, offset: usize),
        "add" => Add(a: Box<ProofTerm>, b: Box<ProofTerm>),
        "sub" => Sub(a: Box<ProofTerm>, b: Box<ProofTerm>),
        "mul" => Mul(a: Box<ProofTerm>, b: Box<ProofTerm>),
        "eq" => Eq(a: Box<ProofTerm>, b: Box<ProofTerm>),
        "ne" => Ne(a: Box<ProofTerm>, b: Box<ProofTerm>),
        "lt" => Lt(a: Box<ProofTerm>, b: Box<ProofTerm>),
        "le" => Le(a: Box<ProofTerm>, b: Box<ProofTerm>),
        "and" => And(a: Box<ProofTerm>, b: Box<ProofTerm>),
        "or" => Or(a: Box<ProofTerm>, b: Box<ProofTerm>),
    }
}

pub fn number(value: impl std::fmt::Display) -> ProofTerm {
    ProofTerm::Int(value.to_string())
}

alaya_ir::tagged! {
    pub enum Explicit {
        "exact" => Exact(fact: ProofTerm),
        "rule" => Rule(name: String, args: Vec<ProofTerm>, premises: Vec<Option<ProofTerm>>),
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum ProofExpression {
    Mode(Mode),
    Explicit(Explicit),
}

alaya_ir::tagged! {
    pub enum ProofSite {
        "proof" => Proof(site: Point, visible: Vec<Place>, steps: Vec<(Option<ProofTerm>, ProofExpression)>),
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Annotations<A = Law> {
    pub using: Vec<LogicalApplication<A>>,
    pub proofs: Vec<ProofSite>,
    pub loans: Vec<Loan>,
}
