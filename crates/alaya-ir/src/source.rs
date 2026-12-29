//! Owned source descriptors. The elaborator interprets text only after the
//! caller has selected a catalog and the actual imported declarations.
use crate::Definition;
use serde::{Deserialize, Serialize};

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
