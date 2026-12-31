//! Checked CFG bindings and optional replay proposals. Lean checks every
//! proof node again in the selected environment before reuse.
use crate::{
    annotation::{Loan, LogicalApplication, ProofSite},
    cfg::{Callee, LinkedBody},
    contract::{Correctness, PublicInterface, Scalar},
    extraction::DefinitionId,
    linking::Library,
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Block, statement, rank and child rows.
pub type Row = (usize, usize, usize, Vec<usize>);

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Certificate {
    pub requested: Correctness,
    pub decreases: Option<Scalar>,
    pub identity: DefinitionId,
    pub imports: Vec<Callee>,
    pub slots: Vec<PublicInterface>,
    pub public: PublicInterface,
    pub plan: Vec<Row>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum NamePart {
    Text(String),
    Index(usize),
}

alaya_ir::tagged! {
    /// Numeric literals use decimal strings so even very large Lean natural
    /// numbers survive transport through a JSON implementation.
    pub enum ProofNode {
        "b" => Bound(index: usize),
        "generated" => Generated(index: usize),
        "c" => Constant(name: Vec<NamePart>, universes: Vec<u8>),
        "ref" => Ref(child: usize),
        "u" => Sort(level: u8),
        "a" => App(head: usize, arg: usize),
        "l" => Lambda(domain: usize, body: usize),
        "f" => Forall(domain: usize, body: usize),
        "d" => Let(domain: usize, value: usize, body: usize),
        "n" => Nat(value: String),
        "s" => String(value: String),
        "p" => Projection(name: Vec<NamePart>, index: usize, value: usize),
    }
}

#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClientSource {
    pub decreases: Option<Scalar>,
    pub body: LinkedBody,
    pub loans: Vec<Loan>,
    pub proofs: Vec<ProofSite>,
}

#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClientSignature {
    pub format: String,
    pub contract: PublicInterface,
    pub using: Vec<LogicalApplication>,
    pub libraries: Vec<Library>,
    pub slots: Vec<PublicInterface>,
}

#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClientKey {
    pub source: ClientSource,
    pub signature: ClientSignature,
}

#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClientProof {
    pub key: ClientKey,
    pub proof: Vec<ProofNode>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerificationReceipt {
    pub ok: bool,
    pub checked: Vec<String>,
    pub evidence: Vec<Certificate>,
    #[serde(default)]
    pub reused: Vec<String>,
    pub proofs: Option<BTreeMap<String, ClientProof>>,
}
