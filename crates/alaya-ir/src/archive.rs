//! Portable proof modules. Only the verifier can certify an archive.
//! A parsed interface supplies names and types during elaboration.
use crate::{
    Definition,
    program::{Book, Law},
    requests::Evidence,
};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Interface {
    pub format: String,
    pub module: String,
    pub profile: String,
    pub definitions: Vec<Definition>,
    pub laws: Vec<Law>,
    pub strategies: Vec<String>,
}

#[derive(Debug, Clone, Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Entry {
    pub imports: Vec<String>,
    pub without: Vec<String>,
    pub interface: Option<Interface>,
    pub implements: Option<Vec<Law>>,
    pub definitions: Vec<Definition>,
    pub program: Book,
    pub evidence: Option<Evidence>,
}

#[derive(Debug, Clone, Deserialize, Serialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Archive {
    pub format: String,
    pub modules: Vec<Entry>,
}

impl Archive {
    pub const FORMAT: &'static str = "alaya/archive/1";

    pub fn submit(&mut self, evidence: Evidence) -> crate::Result<()> {
        let entry = self.modules.last_mut().ok_or("empty proof archive")?;
        entry.evidence = Some(evidence);
        Ok(())
    }

    /// Recover proposals only for the very same archive, including private
    /// dependencies. The receiving verifier still replays the whole proof.
    pub fn recover(&mut self, mut old: Self) {
        if let Some(answers) = old.modules.last_mut().and_then(|m| m.evidence.take())
            && old == *self
            && let Some(last) = self.modules.last_mut()
        {
            last.evidence = Some(answers);
        }
    }
}

#[derive(Debug, Deserialize)]
pub struct ModuleReceipt {
    pub ok: bool,
    pub module: String,
    pub theorems: Vec<TheoremReceipt>,
}

#[derive(Debug, Deserialize)]
pub struct TheoremReceipt {
    pub theorem: String,
    pub exported: bool,
    pub required: usize,
    pub dependencies: Vec<String>,
    pub axioms: Vec<String>,
    pub package_axioms: Vec<String>,
    pub program_axioms: Vec<String>,
}

impl ModuleReceipt {
    pub fn covers(&self, book: &Book) -> bool {
        self.ok
            && self.module == book.module
            && self.theorems.len() == book.programs.len()
            && self.theorems.iter().zip(&book.programs).all(|(r, p)| {
                r.theorem == p.1.id && r.exported == book.exports.contains(&r.theorem)
            })
    }
}
