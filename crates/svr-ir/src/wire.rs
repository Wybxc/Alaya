//! The Lean reader independently decodes the program. Receipt data is
//! useful for publication only after comparing it to the submitted graph.
use crate::certificate::Receipt;
use serde::Deserialize;
use serde_json::Value;
use std::collections::BTreeMap;

pub const FORMAT: &str = "svr/program/2";

#[derive(Debug, Deserialize)]
pub struct Report {
    pub ok: bool,
    pub checked: Vec<String>,
    pub evidence: Vec<Receipt>,
    #[serde(default)]
    pub reused: Vec<String>,
    /// Opaque Lean proof terms are merely candidates for the next run.
    pub proofs: Option<BTreeMap<String, Value>>,
}

// Keep compiler source locations and parameter names out of the verified
// artifact. The location is advisory and never affects a proof goal.
#[derive(serde::Serialize, Deserialize)]
pub struct FunctionSite {
    pub file: String,
    pub line: usize,
    pub column: usize,
    pub text: String,
    pub inputs: Vec<String>,
}
