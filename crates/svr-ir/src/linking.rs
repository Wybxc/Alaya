//! A compiler procedure gains local call slots, resolved predicates and
//! monomorphic law signatures together. Only then can it enter a program.
use crate::{
    annotation::{Annotations, LogicalApplication, Site},
    cfg::{Body, ImportSlot, Terminator},
    contract::{Contract, Predicate, PredicateSource},
    extraction::DefinitionId,
};
use alaya_ir::{archive::Archive, program::Law, source::Associated};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Procedure<Callee, Reference, Application> {
    pub name: String,
    pub body: Body<Callee>,
    #[serde(flatten)]
    pub contract: Contract<Reference>,
    #[serde(flatten)]
    pub annotations: Annotations<Application, Callee>,
}

pub type ExtractedProcedure = Procedure<DefinitionId, PredicateSource, Associated>;
pub type LinkedProcedure = Procedure<ImportSlot, Predicate, Law>;

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LinkedFunction {
    #[serde(flatten)]
    pub function: LinkedProcedure,
    pub identity: DefinitionId,
    pub imports: Vec<DefinitionId>,
}

impl ExtractedProcedure {
    /// Import slots are assigned in first-use order and remain local to the
    /// caller. All calls to the same definition share the same slot.
    pub fn link(
        self,
        identity: DefinitionId,
        predicate: impl FnMut(PredicateSource, usize) -> Result<Predicate, String>,
        mut expected: impl FnMut(Associated, &str) -> Result<Law, String>,
    ) -> Result<LinkedFunction, String> {
        let mut imports = vec![];
        let body = self.body.try_map_calls(|id| {
            let index = imports
                .iter()
                .position(|key| *key == id)
                .unwrap_or_else(|| {
                    imports.push(id);
                    imports.len() - 1
                });
            Ok::<_, String>(ImportSlot(index))
        })?;
        let contract = self.contract.try_map_predicates(predicate)?;
        let mut using = Vec::with_capacity(self.annotations.using.len());
        for LogicalApplication(owner, name, args, instance) in self.annotations.using {
            let law = instance.map(|a| expected(a, &name)).transpose()?;
            using.push(LogicalApplication(owner, name, args, law));
        }
        // A proof can name only the actual terminator of its own block.
        // Resolving its Rust function item must not allocate an import slot.
        let mut proofs = Vec::with_capacity(self.annotations.proofs.len());
        for site in self.annotations.proofs {
            proofs.push(match site {
                Site::Proof(at, visible, steps) => Site::Proof(at, visible, steps),
                Site::ApplySpec(at, visible, steps, callee, places, inputs, returned) => {
                    let Some(Terminator::Call(slot, ..)) =
                        body.blocks.get(at[0]).map(|b| &b.terminator)
                    else {
                        return Err(format!(
                            "{}: apply_spec requires a call in the same block",
                            self.name
                        ));
                    };
                    if imports.get(slot.0) != Some(&callee) {
                        return Err(format!(
                            "{}: apply_spec selected a different callee",
                            self.name
                        ));
                    }
                    Site::ApplySpec(at, visible, steps, *slot, places, inputs, returned)
                }
            });
        }
        Ok(LinkedFunction {
            identity,
            imports,
            function: Procedure {
                name: self.name,
                body,
                contract,
                annotations: Annotations {
                    using,
                    proofs,
                    loans: self.annotations.loans,
                },
            },
        })
    }
}

pub type Library = (String, Archive);

/// A closed, dependency-ordered graph. Only the selected proof archives
/// travel with it. Verification plans and proof candidates enter later.
#[derive(Debug)]
pub struct LinkedProgram {
    pub(crate) functions: Vec<LinkedFunction>,
    pub(crate) libraries: Vec<Library>,
}

impl LinkedProgram {
    pub fn new(libraries: Vec<Library>, functions: Vec<LinkedFunction>) -> Result<Self, String> {
        if functions.is_empty() {
            return Err("empty program".into());
        }
        let mut names = BTreeSet::new();
        let mut available = BTreeSet::new();
        let mut needed = BTreeSet::new();
        for item in &functions {
            let f = &item.function;
            if !names.insert(&f.name) || available.contains(&item.identity) {
                return Err(format!("duplicate Rust definition {}", f.name));
            }
            let mut used = BTreeSet::new();
            for &ImportSlot(i) in f.body.calls() {
                let id = item
                    .imports
                    .get(i)
                    .ok_or_else(|| format!("{}: invalid import slot {i}", f.name))?;
                if !available.contains(id) || (used.insert(id) && i + 1 != used.len()) {
                    return Err(format!("{}: unresolved or out-of-order import {i}", f.name));
                }
            }
            if used.len() != item.imports.len() {
                return Err(format!("{}: duplicate or unused import", f.name));
            }
            needed.extend(f.annotations.using.iter().map(|a| &a.0));
            available.insert(item.identity);
        }
        for (owner, _) in &libraries {
            if !needed.remove(owner) {
                return Err(format!("duplicate or unused proof module {owner}"));
            }
        }
        if let Some(owner) = needed.first() {
            return Err(format!("missing proof module {owner}"));
        }
        Ok(Self {
            functions,
            libraries,
        })
    }

    pub fn functions(&self) -> &[LinkedFunction] {
        &self.functions
    }

    /// Drop a rejected provider and only its transitive clients. Remaining
    /// calls keep their original local slot numbers.
    pub fn without_provider(&mut self, name: &str) -> Result<Vec<String>, String> {
        if !self.functions.iter().any(|item| item.function.name == name) {
            return Err(format!("unknown rejected provider {name}"));
        }
        let mut available = BTreeSet::new();
        let mut blocked = Vec::new();
        self.functions.retain(|item| {
            if item.function.name == name {
                return false;
            }
            if item.imports.iter().all(|dep| available.contains(dep)) {
                available.insert(item.identity);
                true
            } else {
                blocked.push(item.function.name.clone());
                false
            }
        });
        self.libraries.retain(|(owner, _)| {
            self.functions
                .iter()
                .any(|f| f.function.annotations.using.iter().any(|a| a.0 == *owner))
        });
        Ok(blocked)
    }
}
