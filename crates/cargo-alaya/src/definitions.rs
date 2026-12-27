//! Resolve mathematical imports by rustc identity and rebuild definitions
//! without executing code from the selected target.
use crate::Check;
use alaya::{Definition, math::Profile};
use serde::Deserialize;
use serde_json::Value;
use std::collections::BTreeMap;

#[derive(Deserialize)]
struct Decl {
    item: String,
    id: String,
    kind: String,
    file: String,
    text: String,
    catalog: String,
    definitions: Vec<String>,
}

/// Mirror the descriptor factories. A declaration sees just its listed
/// dependencies. A module receives the resulting definitions in source order.
pub(crate) fn resolve(
    report: &Value,
    imports: &[String],
    profile: &Profile,
    owner: &str,
) -> Check<Vec<Definition>> {
    if imports.is_empty() {
        return Ok(Vec::new());
    }
    let items: Vec<Decl> =
        serde_json::from_value(report["math"].clone()).map_err(|e| e.to_string())?;
    let mut defined = BTreeMap::new();
    let mut result = Vec::new();
    for path in imports {
        let mut candidates = items.iter().filter(|d| &d.item == path);
        let item = candidates
            .next()
            .ok_or_else(|| format!("expected a local #[logic] definition for {path}"))?;
        if candidates.next().is_some() || defined.contains_key(path) {
            return Err(format!("ambiguous or repeated definition {path}"));
        }
        if item.kind != "definition" || item.catalog != "standard" {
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
