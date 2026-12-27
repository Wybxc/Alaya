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
    pub(super) math: BTreeMap<&'a str, &'a Value>,
}

pub(super) struct Bundle<'a> {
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

    pub(super) fn close(&self, root: &Value) -> Check<Bundle<'a>> {
        let mut linker = Linker {
            registry: self,
            active: BTreeSet::new(),
            linked: BTreeMap::new(),
            bundle: Bundle {
                functions: vec![],
                sources: BTreeMap::new(),
            },
        };
        for id in root["function_ids"]
            .as_array()
            .ok_or("missing Rust definitions")?
        {
            linker.add(id.as_str().ok_or("invalid Rust definition")?)?;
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
            return Err(format!(
                "{name}: recursive calls are not supported in pure functions"
            ));
        }
        let mut item = function.clone();
        for slot in calls(&mut item["body"])? {
            let callee = if let Some(i) = slot.as_u64() {
                report["function_ids"][i as usize]
                    .as_str()
                    .ok_or("invalid local callee")?
            } else {
                let hash = slot.as_str().ok_or("invalid external callee")?;
                let target = report["external_functions"][hash]
                    .as_str()
                    .ok_or("missing callee path")?;
                let Some(found) = self.registry.items.get(hash) else {
                    return Err(format!(
                        "{name}: call to {target} needs a #[spec] contract from this Cargo build"
                    ));
                };
                if found.function["name"] != target {
                    return Err(format!("{name}: Rust identity differs for {target}"));
                }
                hash
            };
            *slot = json!(self.add(callee)?);
        }
        self.active.remove(key);
        if self.bundle.sources.insert(name, report).is_some() {
            return Err(format!("conflicting Rust paths for {name}"));
        }
        let index = self.bundle.functions.len();
        self.bundle.functions.push(item);
        self.linked.insert(key, index);
        Ok(index)
    }
}

/// Walk just the continuation positions. MIR operands and integers in
/// contracts must never be treated as slots in the function table.
fn calls(body: &mut Value) -> Check<Vec<&mut Value>> {
    let mut todo = vec![body];
    let mut found = Vec::new();
    while let Some(node) = todo.pop() {
        let (op, args) = node
            .as_array_mut()
            .and_then(|a| a.split_first_mut())
            .ok_or("invalid program body")?;
        match (op.as_str(), args) {
            (Some("return" | "unreachable"), []) => (),
            (Some("assign"), [_, _, tail]) | (Some("assert"), [_, tail]) => todo.push(tail),
            (Some("branch"), [_, left, right]) => {
                todo.push(right);
                todo.push(left);
            }
            (Some("call"), [id, _, _, tail]) => {
                found.push(id);
                todo.push(tail);
            }
            _ => return Err("invalid program instruction".into()),
        }
    }
    Ok(found)
}
