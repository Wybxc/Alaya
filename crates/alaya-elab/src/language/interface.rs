//! Pure declarations shared across modules. An exported law does not say
//! whether a Rust function ran or which operand it returned.
use crate::language::{Book, Law, Profile};
use crate::{Catalog, Definition, Result, Ty};
pub use alaya_ir::archive::Interface;
use std::collections::BTreeSet;

pub trait InterfaceExt: Sized {
    fn from_book(
        profile: &Profile,
        book: &Book,
        definitions: Vec<Definition>,
        strategies: &[&str],
    ) -> Result<Self>;
    fn import(&self, profile: &mut Profile) -> Result<Vec<Law>>;
}

impl InterfaceExt for Interface {
    /// Supply the original verifier profile, before declaring local definitions.
    fn from_book(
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
        checked_catalog(&header, profile)?;
        Ok(header)
    }

    /// The returned signatures can be used during elaboration. The Lean
    /// verifier must also check each native theorem before permitting use.
    fn import(&self, profile: &mut Profile) -> Result<Vec<Law>> {
        profile.catalog = checked_catalog(self, profile)?;
        profile.definitions.extend_from_slice(&self.definitions);
        // The provider elaborated implicit BI notation as transparent
        // abbreviations. Preserve the same expansion for its clients.
        profile.local.members.extend(
            self.definitions
                .iter()
                .filter(|d| {
                    d.transparency == crate::Transparency::Transparent
                        && matches!(d.args.first(), Some(Ty::Con(id, _)) if id == "BI")
                })
                .cloned(),
        );
        Ok(self.laws.clone())
    }
}

// Work on a candidate catalog. A rejected import must not leave even
// the earlier definitions of that interface visible to later clients.
fn checked_catalog(header: &Interface, profile: &Profile) -> Result<Catalog> {
    if header.format != "alaya/interface/1"
        || header.profile.is_empty()
        || header.profile != profile.interpretation
    {
        return Err("incompatible interpretation or interface".into());
    }
    if header.module.is_empty() || header.module.contains("::") {
        return Err("invalid module name".into());
    }
    let mut seen = BTreeSet::new();
    let mut catalog = profile.catalog.clone();
    for d in &header.definitions {
        let prefix = format!("{}.", header.module);
        if !d.id.starts_with(&prefix) || d.id.len() == prefix.len() {
            return Err(format!("foreign definition {}", d.id));
        }
        catalog.declare(d)?;
        seen.insert(&d.id);
    }
    for id in header.laws.iter().map(|l| &l.id).chain(&header.strategies) {
        if !seen.insert(id) {
            return Err(format!("duplicate public ID {id}"));
        }
        if !id.split_once("::").is_some_and(|(owner, name)| {
            owner == header.module && !name.is_empty() && !name.contains("::")
        }) {
            return Err(format!("foreign public ID {id}"));
        }
    }
    for law in &header.laws {
        if catalog.rules.iter().any(|r| r.id == law.id) {
            return Err(format!("conflicting public rule {}", law.id));
        }
        if catalog.infer(law.params, &[], &law.statement())? != Ty::Prop {
            return Err(format!("invalid signature {}", law.id));
        }
    }
    Ok(catalog)
}
