//! Public, proof-free descriptions for name resolution and search.
//! Only the verifier can turn an export into a usable theorem.
use crate::language::{Book, Law, Profile};
use crate::{Definition, Result};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Interface {
    pub format: String,
    pub module: String,
    pub profile: String,
    pub definitions: Vec<Definition>,
    pub contracts: Vec<Law>,
    pub theorems: Vec<Law>,
    pub strategies: Vec<String>,
}

impl Interface {
    pub fn from_book(
        book: &Book,
        definitions: Vec<Definition>,
        runtime: &[&str],
        strategies: &[&str],
    ) -> Self {
        let (contracts, theorems) = book
            .programs
            .iter()
            .filter(|p| book.exports.contains(&p.1.id))
            .map(|p| p.1.clone())
            .partition(|law| runtime.contains(&law.id.as_str()));
        Self {
            format: "alaya/interface/1".into(),
            module: book.module.clone(),
            profile: "alaya/standard/1".into(),
            definitions,
            contracts,
            theorems,
            strategies: strategies.iter().map(|s| s.to_string()).collect(),
        }
    }

    pub fn import(&self, profile: &mut Profile) -> Result<Vec<Law>> {
        if self.format != "alaya/interface/1" || self.profile != "alaya/standard/1" {
            return Err("incompatible interface".into());
        }
        for d in &self.definitions {
            profile.catalog.declare(d)?;
        }
        Ok(self
            .contracts
            .iter()
            .chain(self.theorems.iter())
            .cloned()
            .collect())
    }
}
