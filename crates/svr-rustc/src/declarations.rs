//! Model, ownership and specification declarations in the selected Rust target.
mod dictionary;
pub use dictionary::Dictionary;
pub(crate) use dictionary::guarantees;
mod laws;
pub(crate) use laws::{binding, laws, owner};

use crate::{Check, path};
use rustc_ast::LitKind;
use rustc_hir::{ExprKind, def::DefKind, def_id::DefId};
use rustc_middle::ty::{self, TyCtxt};
use svr_ir::extraction::{Declaration, Interpretation};

pub fn is_contract(tcx: TyCtxt<'_>, id: DefId) -> bool {
    let items = tcx.associated_items(id);
    ["__ALAYA_TRAIT", "__ALAYA_MEMBERS", "__ALAYA_IMPL"]
        .iter()
        .all(|key| {
            items
                .in_definition_order()
                .any(|a| a.name().as_str() == *key && tcx.def_kind(a.def_id) == DefKind::AssocConst)
        })
}

fn literal(tcx: TyCtxt<'_>, owner: DefId, key: &str) -> Check<String> {
    let id = tcx
        .associated_items(owner)
        .in_definition_order()
        .find(|item| {
            item.name().as_str() == key && tcx.def_kind(item.def_id) == DefKind::AssocConst
        })
        .ok_or_else(|| format!("missing specification {key}"))?
        .def_id;
    let Some(local) = id.as_local() else {
        return schema(tcx, id);
    };
    let body = tcx
        .hir_maybe_body_owned_by(local)
        .ok_or_else(|| format!("missing local specification {key}"))?;
    if let ExprKind::Lit(lit) = body.value.kind
        && let LitKind::Str(text, _) = lit.node
    {
        return Ok(text.to_string());
    }
    Err(format!("expected a literal specification for {key}"))
}

/// HIR is local to a crate. For a trait in a dependency, read the
/// declaration's own default constant as a typed string from metadata.
/// Calling a method or selecting an impl override would change the claim.
fn schema(tcx: TyCtxt<'_>, id: DefId) -> Check<String> {
    let ty = tcx.type_of(id).instantiate_identity().skip_norm_wip();
    let invalid = "expected a static string for the imported law declarations";
    if !tcx.defaultness(id).has_value()
        || !matches!(ty.kind(), ty::Ref(_, inner, _) if inner.is_str())
    {
        return Err(invalid.into());
    }
    let key = rustc_middle::mir::interpret::GlobalId {
        instance: ty::Instance::new_raw(id, ty::GenericArgs::identity_for_item(tcx, id)),
        promoted: None,
    };
    let env = ty::TypingEnv::post_analysis_no_rigid_aliases(tcx, id);
    let Ok(Ok(valtree)) = tcx.const_eval_global_id_for_typeck(env, key, rustc_span::DUMMY_SP)
    else {
        return Err(invalid.into());
    };
    let bytes = ty::Value { ty, valtree }
        .try_to_raw_bytes(tcx)
        .ok_or(invalid)?;
    std::str::from_utf8(bytes)
        .map(str::to_owned)
        .map_err(|_| invalid.into())
}

/// Describe declarations in any downstream crate. These are typechecked
/// observations, not claims that a provider implements its specification.
pub(crate) fn collect(tcx: TyCtxt<'_>) -> Vec<Declaration> {
    let mut declarations = Vec::new();
    for id in tcx.iter_local_def_id().map(|id| id.to_def_id()) {
        if tcx.def_kind(id) == DefKind::Trait && is_contract(tcx, id) {
            declarations.push(Declaration::Trait {
                owner: path(tcx, id),
                interpretation: tcx
                    .all_local_trait_impls(())
                    .contains_key(&id)
                    .then_some(Interpretation::MethodContracts),
            });
        }
    }
    for (&trait_id, impls) in tcx.all_local_trait_impls(()) {
        let owner = path(tcx, trait_id);
        for &imp in impls {
            let ty = || {
                tcx.type_of(imp)
                    .instantiate_identity()
                    .skip_norm_wip()
                    .to_string()
            };
            let entry = match owner.as_str() {
                "alaya::spec::Model" => {
                    let value = tcx
                        .associated_items(imp)
                        .in_definition_order()
                        .find(|a| a.is_type() && a.name().as_str() == "Value")
                        .map(|v| {
                            tcx.type_of(v.def_id)
                                .instantiate_identity()
                                .skip_norm_wip()
                                .to_string()
                        });
                    let interpretation = (value.is_some()
                        && crate::spec::is_integer_newtype(tcx, imp.to_def_id()))
                    .then_some(Interpretation::IntegerNewtype);
                    Declaration::Model {
                        owner: owner.clone(),
                        ty: ty(),
                        value,
                        interpretation,
                    }
                }
                "alaya::spec::Ownable" => Declaration::Ownership {
                    owner: owner.clone(),
                    ty: ty(),
                },
                _ if is_contract(tcx, trait_id) => Declaration::Contract {
                    owner: owner.clone(),
                    ty: ty(),
                    interpretation: Interpretation::MethodContracts,
                    members: tcx
                        .associated_items(imp)
                        .in_definition_order()
                        .filter(|a| a.is_fn())
                        .map(|a| a.name().to_string())
                        .collect(),
                },
                _ => break,
            };
            declarations.push(entry);
        }
    }
    declarations.sort();
    declarations
}
