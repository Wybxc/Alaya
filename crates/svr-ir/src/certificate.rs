//! User proof instructions and receipts returned by the verifier.
use crate::{contract::Signature, permissions::Point, types::Expr};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Mode {
    Auto,
    Hole,
}
alaya_ir::tagged! {
    pub enum Explicit {
        "exact" => Exact(fact: Expr),
        "rule" => Rule(name: String, args: Vec<Expr>, premises: Vec<Option<Expr>>),
    }
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Evidence {
    Mode(Mode),
    Explicit(Explicit),
}

alaya_ir::tagged! {
    pub enum Script {
        "proof" => Proof(site: Point, steps: Vec<(Option<Expr>, Evidence)>),
    }
}

/// Block, statement, rank and child rows. Lean reconstructs the plan before replay.
pub type Row = (usize, usize, usize, Vec<usize>);

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Receipt {
    pub identity: String,
    pub imports: Vec<String>,
    pub slots: Vec<Signature>,
    pub public: Signature,
    pub plan: Vec<Row>,
}
