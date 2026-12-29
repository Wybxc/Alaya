//! Resolve only the mathematical function items that occur in Rust
//! contracts. A matching name or executable factory is insufficient.
use super::Registry;
use crate::{Check, definitions};
use alaya::{Ty, math::Profile};
use serde_json::{Value, json};
use std::collections::BTreeMap;

pub(super) struct Reference<'a> {
    id: Option<String>,
    path: String,
    expression: &'a mut Value,
}

/// Only propositional connectives can contain predicate calls. Avoid
/// traversing the executable body or the syntax of a ghost definition.
pub(super) fn references(function: &mut Value) -> Check<Vec<Reference<'_>>> {
    let mut pending = Vec::new();
    for (key, clauses) in function.as_object_mut().ok_or("invalid function")? {
        if matches!(key.as_str(), "requires" | "ensures") {
            pending.extend(clauses.as_array_mut().ok_or("invalid clause list")?);
        }
    }
    let mut refs = Vec::new();
    while let Some(expression) = pending.pop() {
        match expression[0].as_str() {
            Some("logic") => {
                let (id, path) = serde_json::from_value(expression[1].clone())
                    .map_err(|e| format!("invalid mathematical reference: {e}"))?;
                refs.push(Reference {
                    id,
                    path,
                    expression,
                });
            }
            Some("not" | "and" | "or" | "iff") => {
                pending.extend(expression.as_array_mut().unwrap().iter_mut().skip(1));
            }
            _ => {}
        }
    }
    Ok(refs)
}

impl Reference<'_> {
    /// Rust gives a library and its test harness different hashes. After
    /// checking the local identity, keep just the path into *this* report
    /// so identical harnesses compare equal. Foreign hashes stay intact.
    pub fn classify(self, report: &Value, external: &mut BTreeMap<String, String>) -> Check<()> {
        let id = self.id.ok_or("missing predicate identity")?;
        if report["math_ids"][&id] == self.path {
            self.expression[1][0] = Value::Null;
        } else {
            external.insert(id, self.path);
        }
        Ok(())
    }

    pub fn bind(self, origin: &Value, registry: &Registry<'_>, profile: &Profile) -> Check<()> {
        let path = self.path;
        let report = match self.id {
            None => origin,
            Some(id) => registry
                .math
                .get(id.as_str())
                .copied()
                .filter(|r| r["math_ids"][&id] == path)
                .ok_or_else(|| {
                    format!("{path} needs a #[logic] definition from this Cargo build")
                })?,
        };
        let declarations = definitions::predicate(report, &path, profile)?;
        let d = declarations.last().ok_or("empty predicate definition")?;
        if d.params != 0 || d.result != Ty::Prop || !d.args.iter().all(|a| a == &Ty::int()) {
            return Err(format!(
                "{path} must be a predicate on mathematical integers"
            ));
        }
        let args = self.expression[2].take();
        let count = args.as_array().ok_or("invalid predicate operands")?.len();
        if d.args.len() != count {
            return Err(format!(
                "{path} expects {} arguments, got {count}",
                d.args.len()
            ));
        }
        // Remove all rustc identities from the portable program. Lean
        // interprets the actual definition and its ordered dependencies.
        *self.expression = json!(["predicate", declarations, args]);
        Ok(())
    }
}
