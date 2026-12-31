//! A compiler procedure gains local call slots, resolved predicates and
//! monomorphic law signatures together. Only then can it enter a program.
mod instances;

use crate::{
    annotation::{Annotations, LogicalApplication, Site},
    cfg::{Body, Callee, ImportSlot, Terminator},
    contract::{Contract, Predicate, PredicateSource, PublicInterface},
    extraction::DefinitionId,
};
use alaya_ir::{archive::Archive, program::Law, source::Associated};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Procedure<Callee, Reference, Application> {
    pub name: String,
    /// Public obligations attached to function pointer arguments, in parameter order.
    #[serde(default = "Vec::new", skip_serializing_if = "Vec::is_empty")]
    pub operations: Vec<(usize, PublicInterface<Reference>)>,
    pub body: Body<Callee>,
    #[serde(flatten)]
    pub contract: Contract<Reference>,
    #[serde(flatten)]
    pub annotations: Annotations<Application, Callee>,
}

impl<C, R, A> Procedure<C, R, A> {
    /// Formal operations may mention a public predicate that is absent
    /// from the caller's own precondition, postcondition and proof sites.
    pub fn libraries(&self) -> impl Iterator<Item = &String> {
        self.annotations.libraries().chain(
            self.operations
                .iter()
                .filter_map(|(_, api)| api.predicate.as_ref())
                .flat_map(|predicate| predicate.libraries()),
        )
    }
}

pub type ExtractedProcedure = Procedure<Callee, PredicateSource, Associated>;
pub type LinkedProcedure = Procedure<ImportSlot, Predicate, Law>;

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LinkedFunction {
    #[serde(flatten)]
    pub function: LinkedProcedure,
    pub identity: DefinitionId,
    pub imports: Vec<Callee>,
}

impl ExtractedProcedure {
    /// Import slots are assigned in first-use order and remain local to the
    /// caller. All calls to the same definition share the same slot.
    pub fn link(
        self,
        identity: DefinitionId,
        mut predicate: impl FnMut(PredicateSource, usize) -> Result<Predicate, String>,
        mut expected: impl FnMut(Associated, &str) -> Result<Law, String>,
    ) -> Result<LinkedFunction, String> {
        let mut imports = vec![];
        let body = self.body.try_map_calls(|mut id| {
            // The Cargo registry checks the concrete type arguments on
            // the definition. Lean checks the resulting typed ABI again.
            if let Callee::Apply {
                function,
                bindings,
                specialization,
            } = &mut id
            {
                specialization.clear();
                if bindings.is_empty() {
                    id = Callee::Direct(*function);
                }
            }
            let index = imports
                .iter()
                .position(|key| *key == id)
                .unwrap_or_else(|| {
                    imports.push(id);
                    imports.len() - 1
                });
            Ok::<_, String>(ImportSlot(index))
        })?;
        let mut operations = vec![];
        for (param, interface) in self.operations {
            operations.push((
                param,
                PublicInterface {
                    signature: interface.signature,
                    heap_budget: interface.heap_budget,
                    allocation_bound: interface.allocation_bound,
                    implicit_resources: interface.implicit_resources,
                    predicate: interface.predicate,
                    contract: interface.contract.try_map_predicates(&mut predicate)?,
                },
            ));
        }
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
                Site::Assertion(at, visible, assertion, rules, steps) => {
                    Site::Assertion(at, visible, assertion, rules, steps)
                }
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
                    if imports.get(slot.0).and_then(Callee::function) != callee.function()
                        || callee.function().is_none()
                    {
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
                operations,
                body,
                contract,
                annotations: Annotations {
                    decreases: self.annotations.decreases,
                    using,
                    proofs,
                    loans: self.annotations.loans,
                },
            },
        })
    }
}

pub type Library = (String, Archive);

/// The driver visits providers before their callers in DFS finish order.
/// Traverse the transpose in reverse finish order to group cycles, then
/// check reachability in the original direction as well. This rejects a
/// forward edge that only *claims* to belong to a recursive component.
fn component_ends(items: &[LinkedFunction]) -> Result<BTreeMap<DefinitionId, usize>, String> {
    let positions: BTreeMap<_, _> = items
        .iter()
        .enumerate()
        .map(|(i, f)| (f.identity, i))
        .collect();
    let mut callers = vec![Vec::new(); items.len()];
    let mut callees = vec![Vec::new(); items.len()];
    for (i, item) in items.iter().enumerate() {
        for key in item.imports.iter().flat_map(Callee::dependencies) {
            let Some(&j) = positions.get(&key) else {
                return Err(format!("{}: unresolved import", item.function.name));
            };
            callers[j].push(i);
            callees[i].push(j);
        }
    }
    let mut ends = BTreeMap::new();
    for last in (0..items.len()).rev() {
        if ends.contains_key(&items[last].identity) {
            continue;
        }
        let mut work = vec![last];
        let mut count = 0;
        while let Some(i) = work.pop() {
            if let std::collections::btree_map::Entry::Vacant(slot) = ends.entry(items[i].identity)
            {
                slot.insert(last);
                count += 1;
                work.extend(&callers[i]);
            }
        }
        if count == 1 {
            continue;
        }
        let mut reached = BTreeSet::new();
        work.push(last);
        while let Some(i) = work.pop() {
            if ends.get(&items[i].identity) == Some(&last) && reached.insert(i) {
                work.extend(&callees[i]);
            }
        }
        if reached.len() != count {
            return Err(format!(
                "{}: out-of-order import",
                items[last].function.name
            ));
        }
    }
    Ok(ends)
}

/// A closed, dependency-ordered graph. Only the selected proof archives
/// travel with it. Verification plans and proof candidates enter later.
#[derive(Debug)]
pub struct LinkedProgram {
    pub(crate) functions: Vec<LinkedFunction>,
    pub(crate) libraries: Vec<Library>,
}

impl LinkedProgram {
    pub fn new(
        libraries: Vec<Library>,
        mut functions: Vec<LinkedFunction>,
    ) -> Result<Self, String> {
        if functions.is_empty() {
            return Err("empty program".into());
        }
        instances::materialize(&mut functions)?;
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
                if used.insert(id) && i + 1 != used.len() {
                    return Err(format!("{}: unresolved or out-of-order import {i}", f.name));
                }
            }
            if used.len() != item.imports.len() {
                return Err(format!("{}: duplicate or unused import", f.name));
            }
            needed.extend(f.libraries());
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
        let ends = component_ends(&functions)?;
        functions.sort_by_key(|item| ends[&item.identity]);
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
        let Some(rejected) = self
            .functions
            .iter()
            .find(|item| item.function.name == name)
        else {
            return Err(format!("unknown rejected provider {name}"));
        };
        let mut callers = BTreeMap::<_, Vec<_>>::new();
        for item in &self.functions {
            for dep in item.imports.iter().flat_map(Callee::dependencies) {
                callers.entry(dep).or_default().push(item.identity);
            }
        }
        let mut work = vec![rejected.identity];
        let mut removed = BTreeSet::new();
        while let Some(id) = work.pop() {
            if removed.insert(id) {
                work.extend(callers.remove(&id).unwrap_or_default());
            }
        }
        let mut blocked = Vec::new();
        self.functions.retain(|item| {
            if !removed.contains(&item.identity) {
                return true;
            }
            if item.function.name != name {
                blocked.push(item.function.name.clone());
            }
            false
        });
        self.libraries.retain(|(owner, _)| {
            self.functions
                .iter()
                .any(|f| f.function.libraries().any(|a| a == owner))
        });
        Ok(blocked)
    }
}
