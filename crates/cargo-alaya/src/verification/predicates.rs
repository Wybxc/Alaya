//! Resolve only the mathematical function items that occur in Rust
//! contracts. A matching name or executable factory is insufficient.
use super::Registry;
use crate::{Check, definitions};
use alaya::{Ty, math::Profile};
use serde_json::Value;
use svr_ir::types::Expr;

pub(super) fn bind(
    expression: &mut Expr,
    origin: &Value,
    registry: &Registry<'_>,
    profile: &Profile,
) -> Check<()> {
    let Expr::Logic((identity, path), args) = expression else {
        return Err("expected a predicate reference".into());
    };
    let path = path.as_str();
    let report = match identity.as_deref() {
        None => origin,
        Some(id) => registry
            .math
            .get(id)
            .copied()
            .filter(|r| r["math_ids"][id] == path)
            .ok_or_else(|| format!("{path} needs a #[logic] definition from this Cargo build"))?,
    };
    let declarations = definitions::predicate(report, path, profile)?;
    let d = declarations.last().ok_or("empty predicate definition")?;
    if d.params != 0 || d.result != Ty::Prop || !d.args.iter().all(|a| a == &Ty::int()) {
        return Err(format!(
            "{path} must be a predicate on mathematical integers"
        ));
    }
    let count = args.len();
    if d.args.len() != count {
        return Err(format!(
            "{path} expects {} arguments, got {count}",
            d.args.len()
        ));
    }
    // Remove all rustc identities from the portable program. Lean
    // interprets the actual definition and its ordered dependencies.
    *expression = Expr::Predicate(declarations, std::mem::take(args));
    Ok(())
}
