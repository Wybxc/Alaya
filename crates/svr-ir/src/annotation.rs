//! Proof inputs are indexed by the original MIR location. A proof can
//! read an operand only after the verifier checks its visibility and access.
use crate::{
    cfg::{Operand, Place, Point},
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
    pub enum Explicit {
        "exact" => Exact(fact: Operand),
        "rule" => Rule(name: String, args: Vec<Operand>, premises: Vec<Option<Operand>>),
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
        "proof" => Proof(site: Point, visible: Vec<Place>, steps: Vec<(Option<Operand>, ProofExpression)>),
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Annotations<A = Law> {
    pub using: Vec<LogicalApplication<A>>,
    pub proofs: Vec<ProofSite>,
    pub loans: Vec<Loan>,
}
