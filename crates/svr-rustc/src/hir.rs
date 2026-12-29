//! Resolve mathematical declarations through HIR and actual definition identities.
use crate::{Check, declarations};
use rustc_ast::LitKind;
use rustc_hir::{ExprKind, def::DefKind, def_id::DefId};
use rustc_middle::ty::{self, TyCtxt};
use serde_json::{Value, json};

pub fn path(tcx: TyCtxt<'_>, id: DefId) -> String {
    let mut text = tcx.crate_name(id.krate).to_string();
    for component in &tcx.def_path(id).data {
        if let Some(name) = component.data.get_opt_name() {
            text.push_str("::");
            text.push_str(name.as_str());
        }
    }
    text
}

/// Generated descriptors and proof markers are recognized by the expanding
/// macro as well as their typed shape. User-defined names remain ordinary Rust.
pub(crate) fn generated_by(
    tcx: TyCtxt<'_>,
    id: rustc_hir::def_id::LocalDefId,
    names: &[&str],
) -> bool {
    let generated = |span: rustc_span::Span| {
        span.ctxt().outer_expn_data().macro_def_id.is_some_and(|m| {
            tcx.crate_name(m.krate).as_str() == "alaya_macros"
                && names.contains(&tcx.item_name(m).as_str())
        })
    };
    generated(tcx.def_span(id)) || tcx.def_ident_span(id).is_some_and(generated)
}

/// A DefId is local to one compiler invocation. The DefPathHash contains
/// both the disambiguated crate and item identities. Only compare hashes
/// produced by this Cargo check, never across stored artifacts.
pub(crate) fn identity(tcx: TyCtxt<'_>, id: DefId) -> String {
    let key = tcx.def_path_hash(id);
    format!(
        "{:016x}{:016x}",
        key.stable_crate_id().as_u64(),
        key.local_hash().as_u64()
    )
}

/// Read the typed constructors expanded by the module and math attributes.
/// HIR includes external modules, cfg selection and include! expansions.
pub(crate) fn sources(tcx: TyCtxt<'_>, report: &mut Value) -> Check<()> {
    let mut books = Vec::new();
    let mut math = Vec::new();
    let mut factories = std::collections::HashSet::new();
    let mut imported = Vec::new();
    for id in tcx.iter_local_def_id() {
        if tcx.def_kind(id) != DefKind::Const {
            continue;
        }
        let key = tcx.item_name(id.to_def_id());
        let (ty_name, items) = match key.as_str() {
            "BOOK" => ("alaya_elab::language::Source", &mut books),
            "__ALAYA_MATH" if generated_by(tcx, id, &["logic", "goal"]) => {
                ("alaya_elab::math::Source", &mut math)
            }
            _ => continue,
        };
        let ty = tcx.type_of(id).instantiate_identity().skip_norm_wip();
        let ty::Adt(adt, _) = ty.kind() else { continue };
        if path(tcx, adt.did()) != ty_name {
            continue;
        }
        let body = tcx.hir_body_owned_by(id);
        let ExprKind::Struct(_, fields, _) = body.value.kind else {
            return Err("expected a literal Alaya source descriptor".into());
        };
        let owner = if key.as_str() == "__ALAYA_MATH" {
            let parent = tcx.parent(id.to_def_id());
            factories.insert(parent);
            parent
        } else {
            id.to_def_id()
        };
        let mut descriptor = json!({"item": path(tcx, owner)});
        for field in fields {
            if field.ident.name.as_str() == "definitions" {
                // Follow typed function references. An import alias, nested
                // module or cfg switch can change the actual definition.
                let ExprKind::AddrOf(_, _, array) = field.expr.kind else {
                    return Err("expected a definition slice".into());
                };
                let ExprKind::Array(entries) = array.kind else {
                    return Err("expected a literal definition list".into());
                };
                let mut references = Vec::new();
                for entry in entries {
                    let ExprKind::Path(ref p) = entry.kind else {
                        return Err("expected a function path in definitions".into());
                    };
                    let def = tcx
                        .typeck(id)
                        .qpath_res(p, entry.hir_id)
                        .opt_def_id()
                        .ok_or("unresolved mathematical definition")?;
                    imported.push(def);
                    references.push(path(tcx, def));
                }
                descriptor["definitions"] = json!(references);
                continue;
            }
            let ExprKind::Lit(lit) = field.expr.kind else {
                return Err("non-literal source field".into());
            };
            let LitKind::Str(text, _) = lit.node else {
                return Err("non-string source field".into());
            };
            descriptor[field.ident.name.as_str()] = Value::String(text.to_string());
        }
        items.push(descriptor);
    }
    // Matching a textual path alone would let a crate of the same name,
    // or an ordinary function returning a Definition, stand in for an item.
    for def in imported {
        if !factories.contains(&def) {
            return Err(format!(
                "expected a local #[logic] definition for {}",
                path(tcx, def)
            ));
        }
    }
    declarations::laws(tcx, &mut books)?;
    if !factories.is_empty() {
        report["math_ids"] = Value::Object(
            factories
                .into_iter()
                .map(|id| (identity(tcx, id), json!(path(tcx, id))))
                .collect(),
        );
    }
    report["books"] = Value::Array(books);
    report["math"] = Value::Array(math);
    Ok(())
}
