//! Resolve mathematical imports by rustc identity and rebuild definitions
//! without executing code from the selected target.
use crate::{
    Definition, Result,
    math::Profile,
    source::{DeclarationKind, MathSource},
};
use std::collections::{BTreeMap, BTreeSet};

type Items<'a> = BTreeMap<&'a str, &'a MathSource>;

fn index<'a>(items: impl IntoIterator<Item = &'a MathSource>) -> Result<Items<'a>> {
    let mut by_path = BTreeMap::new();
    for item in items {
        if by_path.insert(item.item.as_str(), item).is_some() {
            return Err(format!("ambiguous definition {}", item.item));
        }
    }
    Ok(by_path)
}

fn lookup<'a>(items: &Items<'a>, path: &str) -> Result<&'a MathSource> {
    items
        .get(path)
        .copied()
        .ok_or_else(|| format!("expected a local #[logic] definition for {path}"))
}

/// A contract selects one predicate. Follow that declaration's own
/// dependency lists, sharing a common ancestor only once.
pub fn integer_predicate<'a>(
    count: usize,
    sources: impl IntoIterator<Item = &'a MathSource>,
    path: &str,
    profile: &Profile,
) -> Result<Vec<Definition>> {
    let items = index(sources)?;
    let (owner, _) = path.split_once("::").ok_or("missing definition owner")?;
    let mut pending = vec![(path, false)];
    let mut order = Vec::new();
    let mut seen = BTreeSet::new();
    let mut active = BTreeSet::new();
    while let Some((item, done)) = pending.pop() {
        if seen.contains(item) {
            continue;
        }
        if done {
            active.remove(item);
            seen.insert(item);
            order.push(item.to_owned());
        } else {
            if !active.insert(item) {
                return Err(format!("cyclic mathematical definitions at {item}"));
            }
            let decl = lookup(&items, item)?;
            pending.push((item, true));
            pending.extend(decl.definitions.iter().rev().map(|s| (s.as_str(), false)));
        }
    }
    let definitions = elaborate(&items, &order, profile, owner)?;
    let d = definitions.last().ok_or("empty predicate definition")?;
    if d.params != 0
        || d.result != crate::Ty::Prop
        || !d.args.iter().all(|a| a == &crate::Ty::int())
    {
        return Err(format!(
            "{path} must be a predicate on mathematical integers"
        ));
    }
    if d.args.len() != count {
        return Err(format!(
            "{path} expects {} arguments, got {count}",
            d.args.len()
        ));
    }
    Ok(definitions)
}

/// Mirror the descriptor factories. A declaration sees just its listed
/// dependencies. A module receives the resulting definitions in source order.
pub fn resolve<'a>(
    sources: impl IntoIterator<Item = &'a MathSource>,
    imports: &[String],
    profile: &Profile,
    owner: &str,
) -> Result<Vec<Definition>> {
    if imports.is_empty() {
        return Ok(Vec::new());
    }
    let items = index(sources)?;
    elaborate(&items, imports, profile, owner)
}

fn elaborate(
    items: &Items<'_>,
    imports: &[String],
    profile: &Profile,
    owner: &str,
) -> Result<Vec<Definition>> {
    let mut defined = BTreeMap::new();
    let mut result = Vec::new();
    for path in imports {
        let item = lookup(items, path)?;
        if defined.contains_key(path) {
            return Err(format!("ambiguous or repeated definition {path}"));
        }
        if item.kind != DeclarationKind::Definition || item.catalog != "standard" {
            return Err(format!(
                "{path} must be a #[logic] definition using the standard catalog"
            ));
        }
        // Reuse the trusted interpretation selected by the client, including
        // its mathematical types and the imported public definitions.
        let mut db = profile.catalog.clone();
        for dependency in &item.definitions {
            let d = defined.get(dependency).ok_or_else(|| {
                format!("{path} requires {dependency} earlier in definitions(...)")
            })?;
            db.declare(d)?;
        }
        // Unqualified declarations belong to the importing module. Keep
        // explicitly qualified IDs stable across packages.
        let id = if item.id.contains('.') {
            item.id.clone()
        } else {
            format!("{owner}.{}", item.id)
        };
        let def = Profile::new(db)
            .definition(&id, &item.text)
            .map_err(|e| format!("{} ({path}): {e}", item.file))?;
        defined.insert(path.clone(), def.clone());
        result.push(def);
    }
    Ok(result)
}
