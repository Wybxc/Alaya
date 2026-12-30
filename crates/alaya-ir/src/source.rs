//! Owned source descriptors. The elaborator interprets text only after the
//! caller has selected a catalog and the actual imported declarations.
use crate::Definition;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Associated {
    /// Signatures come from the trait, even when a concrete impl repeats them.
    pub signatures: Vec<String>,
    pub value: String,
    pub members: Vec<Definition>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BookSource {
    pub item: String,
    pub module: String,
    pub file: String,
    pub text: String,
    pub definitions: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub associated: Option<Associated>,
    /// A local derivation is replayed with the procedure that requested it.
    /// It cannot be selected or published as a standalone Cargo interface.
    /// Map generated declaration lines back to the invocations that supplied them.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub local: BTreeMap<usize, SourceLocation>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SourceLocation {
    pub file: String,
    pub line: usize,
    pub column: usize,
    pub text: String,
}

impl BookSource {
    pub fn path(&self) -> &str {
        self.item.strip_suffix("::BOOK").unwrap_or(&self.item)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum DeclarationKind {
    Definition,
    Goal,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MathSource {
    pub item: String,
    pub id: String,
    pub kind: DeclarationKind,
    pub catalog: String,
    pub file: String,
    pub text: String,
    pub definitions: Vec<String>,
}
