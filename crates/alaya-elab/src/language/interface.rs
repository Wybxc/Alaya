//! Pure declarations shared across modules. An exported law does not say
//! whether a Rust function ran or which operand it returned.
use crate::language::{Book, Law, Profile};
use crate::{Catalog, Definition, Result, Ty};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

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

impl Interface {
    /// Supply the original verifier profile, before declaring local definitions.
    pub fn from_book(
        profile: &Profile,
        book: &Book,
        definitions: Vec<Definition>,
        strategies: &[&str],
    ) -> Result<Self> {
        let laws = book
            .exports
            .iter()
            .map(|id| {
                let mut candidates = book.programs.iter().filter(|p| &p.1.id == id);
                let p = candidates
                    .next()
                    .ok_or_else(|| format!("missing export {id}"))?;
                if candidates.next().is_some() {
                    return Err(format!("duplicate export {id}"));
                }
                Ok(p.1.clone())
            })
            .collect::<Result<_>>()?;
        let header = Self {
            format: "alaya/interface/1".into(),
            module: book.module.clone(),
            profile: profile.interpretation.clone(),
            definitions,
            laws,
            strategies: strategies.iter().map(|s| s.to_string()).collect(),
        };
        header.checked_catalog(profile)?;
        Ok(header)
    }

    // Work on a candidate catalog. A rejected import must not leave even
    // the earlier definitions of that interface visible to later clients.
    fn checked_catalog(&self, profile: &Profile) -> Result<Catalog> {
        if self.format != "alaya/interface/1"
            || self.profile.is_empty()
            || self.profile != profile.interpretation
        {
            return Err("incompatible interpretation or interface".into());
        }
        if self.module.is_empty() || self.module.contains("::") {
            return Err("invalid module name".into());
        }
        let mut seen = BTreeSet::new();
        let mut catalog = profile.catalog.clone();
        for d in &self.definitions {
            let prefix = format!("{}.", self.module);
            if !d.id.starts_with(&prefix) || d.id.len() == prefix.len() {
                return Err(format!("foreign definition {}", d.id));
            }
            catalog.declare(d)?;
            seen.insert(&d.id);
        }
        for id in self.laws.iter().map(|l| &l.id).chain(&self.strategies) {
            if !seen.insert(id) {
                return Err(format!("duplicate public ID {id}"));
            }
            if !id.split_once("::").is_some_and(|(owner, name)| {
                owner == self.module && !name.is_empty() && !name.contains("::")
            }) {
                return Err(format!("foreign public ID {id}"));
            }
        }
        for law in &self.laws {
            if catalog.rules.iter().any(|r| r.id == law.id) {
                return Err(format!("conflicting public rule {}", law.id));
            }
            if catalog.infer(law.params, &[], &law.statement())? != Ty::Prop {
                return Err(format!("invalid signature {}", law.id));
            }
        }
        Ok(catalog)
    }

    /// The returned signatures can be used during elaboration. The Lean
    /// verifier must also check each native theorem before permitting use.
    pub fn import(&self, profile: &mut Profile) -> Result<Vec<Law>> {
        profile.catalog = self.checked_catalog(profile)?;
        profile.definitions.extend_from_slice(&self.definitions);
        Ok(self.laws.clone())
    }
}
