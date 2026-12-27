//! Model, ownership and specification declarations in the selected Rust target.
use crate::path;
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::ty::TyCtxt;
use serde_json::{Value, json};

pub(crate) fn is_contract(tcx: TyCtxt<'_>, id: DefId) -> bool {
    tcx.associated_items(id)
        .in_definition_order()
        .any(|a| a.name().as_str() == "__ALAYA_IMPL")
}

/// Describe declarations in any downstream crate. These are typechecked
/// observations, not claims that a provider implements its specification.
pub(crate) fn collect(tcx: TyCtxt<'_>) -> Vec<Value> {
    let mut declarations = Vec::new();
    for id in tcx.iter_local_def_id().map(|id| id.to_def_id()) {
        if tcx.def_kind(id) == DefKind::Trait && is_contract(tcx, id) {
            declarations.push(json!({"kind": "trait", "trait": path(tcx, id)}));
        }
    }
    for (&trait_id, impls) in tcx.all_local_trait_impls(()) {
        let owner = path(tcx, trait_id);
        let kind = match owner.as_str() {
            "alaya::spec::Model" => "model",
            "alaya::spec::Ownable" => "ownership",
            _ if is_contract(tcx, trait_id) => "contract",
            _ => continue,
        };
        for &imp in impls {
            let t = tcx.type_of(imp).instantiate_identity().skip_norm_wip();
            let mut entry = json!({"kind":kind, "trait":owner, "type":t.to_string()});
            let items = tcx.associated_items(imp).in_definition_order();
            if kind == "model" {
                if let Some(v) = items
                    .into_iter()
                    .find(|a| a.is_type() && a.name().as_str() == "Value")
                {
                    let value = tcx.type_of(v.def_id).instantiate_identity().skip_norm_wip();
                    entry["value"] = json!(value.to_string());
                }
            } else if kind == "contract" {
                entry["members"] = json!(
                    items
                        .into_iter()
                        .filter(|a| a.is_fn())
                        .map(|a| a.name().to_string())
                        .collect::<Vec<_>>()
                );
            }
            declarations.push(entry);
        }
    }
    declarations.sort_by_cached_key(Value::to_string);
    declarations
}
