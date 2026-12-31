//! Close a graph using only identities from the selected compilation.
//! Display paths select candidate Cargo units and identify diagnostics.
use crate::{Check, TargetReport};
use std::collections::{BTreeMap, BTreeSet};
use svr_ir::extraction::{DefinitionId, ExtractedFunction};

pub(crate) fn missing_crates(reports: &[TargetReport]) -> BTreeMap<&str, BTreeSet<DefinitionId>> {
    let present = reports
        .iter()
        .flat_map(|r| {
            r.functions
                .iter()
                .map(|f| f.identity)
                .chain(r.math.iter().map(|d| d.identity))
        })
        .collect::<BTreeSet<_>>();
    let mut missing = BTreeMap::new();
    for (id, name) in reports.iter().flat_map(|r| &r.external_functions) {
        if !present.contains(id)
            && let Some((krate, _)) = name.split_once("::")
        {
            missing
                .entry(krate)
                .or_insert_with(BTreeSet::new)
                .insert(*id);
        }
    }
    missing
}

#[derive(Clone, Copy)]
struct Definition<'a> {
    report: &'a TargetReport,
    item: &'a ExtractedFunction,
}

pub(crate) struct Registry<'a> {
    items: BTreeMap<DefinitionId, Definition<'a>>,
    pub(crate) math: BTreeMap<DefinitionId, (&'a str, &'a TargetReport)>,
}

/// Reachable compiler inputs in dependency order. Profiles and archives
/// are selected only after proof-module dependencies have been discovered.
#[derive(Default)]
pub(crate) struct Bundle<'a> {
    pub unsupported: Vec<(String, String)>,
    pub functions: Vec<&'a ExtractedFunction>,
    pub sources: BTreeMap<String, &'a TargetReport>,
}

impl<'a> Registry<'a> {
    pub(crate) fn new(reports: &[&'a TargetReport]) -> Check<Self> {
        let mut items = BTreeMap::new();
        let mut math = BTreeMap::new();
        for &report in reports {
            for d in &report.math {
                let path = d.source.item.as_str();
                if items.contains_key(&d.identity)
                    || math.insert(d.identity, (path, report)).is_some()
                {
                    return Err(format!("ambiguous mathematical definition {path}"));
                }
            }
            for item in &report.functions {
                if math.contains_key(&item.identity)
                    || items
                        .insert(item.identity, Definition { report, item })
                        .is_some()
                {
                    return Err(format!("ambiguous Rust definition {}", item.function.name));
                }
            }
        }
        Ok(Self { items, math })
    }

    pub(crate) fn close(&self, root: &TargetReport) -> Bundle<'a> {
        let mut linker = Linker {
            registry: self,
            active: BTreeSet::new(),
            linked: BTreeSet::new(),
            bundle: Bundle::default(),
        };
        for item in &root.functions {
            let start = linker.bundle.functions.len();
            if let Err(reason) = linker.add(item.identity) {
                // Roll back providers reached only from this rejected root.
                linker.active.clear();
                for f in linker.bundle.functions.drain(start..) {
                    linker.linked.remove(&f.identity);
                    linker.bundle.sources.remove(&f.function.name);
                }
                linker
                    .bundle
                    .unsupported
                    .push((item.function.name.clone(), reason));
            }
        }
        linker.bundle
    }
}

struct Linker<'a, 'r> {
    registry: &'r Registry<'a>,
    active: BTreeSet<DefinitionId>,
    linked: BTreeSet<DefinitionId>,
    bundle: Bundle<'a>,
}

impl Linker<'_, '_> {
    fn add(&mut self, id: DefinitionId) -> Check<()> {
        // Keep the back edge in the MIR. SVR closes the component only
        // after checking a bounded call rule for every member.
        if self.linked.contains(&id) || self.active.contains(&id) {
            return Ok(());
        }
        let &Definition { report, item } = self
            .registry
            .items
            .get(&id)
            .ok_or("unknown Rust definition")?;
        let name = &item.function.name;
        if self.active.len() >= 256 {
            return Err(format!("{name}: excessively deep contract dependency"));
        }
        self.active.insert(id);
        for call in item.function.body.calls() {
            if let Some(id) = call.function()
                && let Some(def) = self.registry.items.get(&id)
            {
                let args = match call {
                    svr_ir::cfg::Callee::Apply { specialization, .. } => specialization.as_slice(),
                    _ => &[],
                };
                if def.item.specialization != args {
                    return Err(format!(
                        "{name}: operation type arguments differ from the checked signature of {}",
                        def.item.function.name
                    ));
                }
            }
        }
        for key in item.function.body.calls().flat_map(|c| c.dependencies()) {
            let callee = &key;
            let target = report.external_functions.get(callee);
            let Some(found) = self.registry.items.get(callee) else {
                let target = target.map_or("a local function", String::as_str);
                return Err(format!(
                    "{name}: call to {target} has no supported body in this Cargo build"
                ));
            };
            if let Some(target) = target
                && &found.item.function.name != target
            {
                return Err(format!("{name}: Rust identity differs for {target}"));
            }
            self.add(*callee)?;
        }
        self.active.remove(&id);
        let std::collections::btree_map::Entry::Vacant(entry) =
            self.bundle.sources.entry(name.clone())
        else {
            return Err(format!("conflicting Rust paths for {name}"));
        };
        entry.insert(report);
        self.bundle.functions.push(item);
        self.linked.insert(id);
        Ok(())
    }
}
