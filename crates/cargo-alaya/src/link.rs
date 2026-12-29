//! Close a Rust call graph using the actual definitions from one Cargo
//! compilation. External names are diagnostic. Neither a published
//! contract nor a same-named function can stand in for a missing body.
use crate::Check;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

/// Names identify possible Cargo units only. Linking below requires
/// the complete definition identity from the resulting compilation.
pub(crate) fn missing_crates(reports: &[Value]) -> BTreeMap<&str, BTreeSet<&str>> {
    let present = reports
        .iter()
        .filter_map(|r| r["function_ids"].as_array())
        .flatten()
        .filter_map(Value::as_str)
        .chain(
            reports
                .iter()
                .filter_map(|r| r["math_ids"].as_object())
                .flat_map(|m| m.keys().map(String::as_str)),
        )
        .collect::<BTreeSet<_>>();
    let mut missing = BTreeMap::new();
    for (key, name) in reports
        .iter()
        .filter_map(|r| r["external_functions"].as_object())
        .flatten()
        .filter(|(id, _)| !present.contains(id.as_str()))
    {
        if let Some((krate, _)) = name.as_str().and_then(|n| n.split_once("::")) {
            missing
                .entry(krate)
                .or_insert_with(BTreeSet::new)
                .insert(key.as_str());
        }
    }
    missing
}

#[derive(Clone, Copy)]
struct Definition<'a> {
    report: &'a Value,
    function: &'a Value,
}

#[derive(Default)]
pub(crate) struct Registry<'a> {
    items: BTreeMap<&'a str, Definition<'a>>,
    pub(crate) math: BTreeMap<&'a str, &'a Value>,
}

pub(crate) struct Bundle<'a> {
    pub unsupported: Vec<(&'a str, String)>,
    pub functions: Vec<Value>,
    pub sources: BTreeMap<&'a str, &'a Value>,
}

impl<'a> Registry<'a> {
    pub(crate) fn new(reports: &[&'a Value]) -> Check<Self> {
        let mut items = BTreeMap::new();
        let mut math = BTreeMap::new();
        for &report in reports {
            if let Some(ids) = report["math_ids"].as_object() {
                for (id, path) in ids {
                    if math.insert(id.as_str(), report).is_some() {
                        return Err(format!("ambiguous mathematical definition {path}"));
                    }
                }
            }
            let Some(ids) = report["function_ids"].as_array() else {
                continue;
            };
            let functions = report["functions"]
                .as_array()
                .ok_or("missing Rust bodies")?;
            if ids.len() != functions.len() {
                return Err("inconsistent rustc function identities".into());
            }
            for (id, function) in ids.iter().zip(functions) {
                let id = id.as_str().ok_or("invalid rustc function identity")?;
                if items.insert(id, Definition { report, function }).is_some() {
                    return Err(format!("ambiguous Rust definition {}", function["name"]));
                }
            }
        }
        Ok(Self { items, math })
    }

    pub(crate) fn close(&self, root: &Value) -> Check<Bundle<'a>> {
        let mut linker = Linker {
            registry: self,
            active: BTreeSet::new(),
            linked: BTreeMap::new(),
            bundle: Bundle {
                functions: vec![],
                unsupported: vec![],
                sources: BTreeMap::new(),
            },
        };
        for id in root["function_ids"]
            .as_array()
            .ok_or("missing Rust definitions")?
        {
            let key = id.as_str().ok_or("invalid Rust definition")?;
            let start = linker.bundle.functions.len();
            if let Err(reason) = linker.add(key) {
                // Roll back providers reached only from this rejected root.
                linker.active.clear();
                linker.linked.retain(|_, index| *index < start);
                for f in linker.bundle.functions.drain(start..) {
                    linker.bundle.sources.remove(f["name"].as_str().unwrap());
                }
                let label = self.items[key].function["name"]
                    .as_str()
                    .ok_or("invalid Rust path")?;
                linker.bundle.unsupported.push((label, reason));
            }
        }
        Ok(linker.bundle)
    }
}

struct Linker<'a, 'r> {
    registry: &'r Registry<'a>,
    active: BTreeSet<&'a str>,
    linked: BTreeMap<&'a str, usize>,
    bundle: Bundle<'a>,
}

impl Linker<'_, '_> {
    /// Assign a slot only after the entire implementation of every callee
    /// has a slot. A diamond shares its provider. Unused dependencies stay
    /// outside the client's proof, including unused local proof imports.
    fn add(&mut self, id: &str) -> Check<usize> {
        if let Some(&index) = self.linked.get(id) {
            return Ok(index);
        }
        let (&key, &Definition { report, function }) = self
            .registry
            .items
            .get_key_value(id)
            .ok_or("unknown Rust definition")?;
        let name = function["name"].as_str().ok_or("invalid Rust path")?;
        if self.active.len() >= 256 {
            return Err(format!("{name}: excessively deep contract dependency"));
        }
        if !self.active.insert(key) {
            return Err(format!("{name}: recursive calls need a termination proof"));
        }
        let mut item = function.clone();
        let mut imports = Vec::<String>::new();
        for slot in calls(&mut item["body"])? {
            let callee = slot.as_str().ok_or("invalid Rust function identity")?;
            let Some(found) = self.registry.items.get(callee) else {
                let target = report["external_functions"][callee]
                    .as_str()
                    .unwrap_or("a local function");
                return Err(format!(
                    "{name}: call to {target} has no supported body in this Cargo build"
                ));
            };
            if let Some(target) = report["external_functions"][callee].as_str()
                && found.function["name"] != target
            {
                return Err(format!("{name}: Rust identity differs for {target}"));
            }
            self.add(callee)?;
            // A slot is local to this body, in first-use order. Keep the
            // exact rustc definition in the separate link environment.
            let index = imports.iter().position(|s| s == callee).unwrap_or_else(|| {
                imports.push(callee.to_owned());
                imports.len() - 1
            });
            *slot = json!(index);
        }
        item["identity"] = json!(key);
        item["imports"] = json!(imports);
        item["evidence"] = Value::Null;
        self.active.remove(key);
        let std::collections::btree_map::Entry::Vacant(entry) = self.bundle.sources.entry(name)
        else {
            return Err(format!("conflicting Rust paths for {name}"));
        };
        entry.insert(report);
        let index = self.bundle.functions.len();
        self.bundle.functions.push(item);
        self.linked.insert(key, index);
        Ok(index)
    }
}

/// Only call terminators carry function identities. No scalar, block
/// index, proof obligation or loan is ever interpreted as a callee.
fn calls(body: &mut Value) -> Check<Vec<&mut Value>> {
    let mut found = Vec::new();
    for block in body["blocks"].as_array_mut().ok_or("invalid MIR blocks")? {
        let term = block["terminator"]
            .as_array_mut()
            .ok_or("invalid terminator")?;
        if let [op, id, _, _, _] = term.as_mut_slice()
            && op == "call"
        {
            found.push(id);
        }
    }
    Ok(found)
}

/// Local slots never change when an unrelated provider fails. Follow
/// the retained rustc identities through the topologically ordered bundle.
pub(crate) fn without_provider(functions: &mut Vec<Value>, name: &str) -> Check<Vec<String>> {
    let mut available = BTreeSet::new();
    let mut blocked = Vec::new();
    let mut removed = false;
    for f in std::mem::take(functions) {
        let label = f["name"].as_str().ok_or("invalid function name")?;
        if label == name {
            removed = true;
            continue;
        }
        let mut ready = true;
        for dep in f["imports"].as_array().ok_or("invalid call slots")? {
            if !available.contains(dep.as_str().ok_or("invalid target identity")?) {
                ready = false;
                break;
            }
        }
        if ready {
            available.insert(
                f["identity"]
                    .as_str()
                    .ok_or("invalid definition")?
                    .to_owned(),
            );
            functions.push(f);
        } else {
            blocked.push(label.to_owned());
        }
    }
    if !removed {
        return Err(format!("unknown rejected provider {name}"));
    }
    Ok(blocked)
}
