//! Bind the concrete Rust projections and forwarding methods.
use super::local;
use crate::{Check, path};
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::{
    mir::{self, BorrowKind, ProjectionElem, Rvalue, StatementKind, TerminatorKind},
    ty::{self, Ty, TyCtxt, TypingEnv, Unnormalized},
};
use serde_json::{Value, json};

fn is_contract(tcx: TyCtxt<'_>, id: DefId) -> bool {
    tcx.associated_items(id)
        .in_definition_order()
        .any(|a| a.name().as_str() == "__ALAYA_IMPL")
}

/// Describe declarations in any downstream crate. These are typechecked
/// observations, not claims that a provider implements its specification.
pub(super) fn declarations(tcx: TyCtxt<'_>) -> Vec<Value> {
    let mut declarations = Vec::new();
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

fn name<'tcx>(tcx: TyCtxt<'tcx>, t: Ty<'tcx>) -> Check<String> {
    Ok(match t.kind() {
        ty::Int(_) | ty::Uint(_) => t.to_string(),
        ty::Ref(_, inner, m) if m.is_mut() => format!("&mut {}", name(tcx, inner)?),
        ty::Tuple(ts) if ts.len() == 2 => format!("({},{})", name(tcx, ts[0])?, name(tcx, ts[1])?),
        ty::Adt(_, args) if t.is_box_global(tcx) => format!("Box<{}>", name(tcx, args.type_at(0))?),
        ty::Adt(def, args) if args.is_empty() => path(tcx, def.did()),
        ty::Adt(def, args) if args.len() == 1 => {
            format!("{}<{}>", path(tcx, def.did()), name(tcx, args.type_at(0))?)
        }
        _ => return Err(format!("unsupported model type {t}")),
    })
}

// Follow the exported API. The downstream crate owns its registry,
// while the projection trait and the typed descriptors live in Alaya.
fn api(tcx: TyCtxt<'_>, route: &str) -> Check<DefId> {
    let mut module = tcx
        .crates(())
        .iter()
        .find(|&&id| tcx.crate_name(id).as_str() == "alaya")
        .ok_or("missing alaya dependency")?
        .as_def_id();
    for key in route.split("::") {
        module = tcx
            .module_children(module)
            .iter()
            .find(|item| {
                item.ident.name.as_str() == key
                    && item
                        .res
                        .opt_def_id()
                        .map(|did| tcx.def_kind(did))
                        .is_some_and(|k| {
                            matches!(k, DefKind::Mod | DefKind::Trait | DefKind::Struct)
                        })
            })
            .and_then(|item| item.res.opt_def_id())
            .ok_or_else(|| format!("missing alaya::{route}"))?;
    }
    Ok(module)
}

fn models(tcx: TyCtxt<'_>) -> Check<Value> {
    let mut models = json!({});
    let env = TypingEnv::fully_monomorphized();
    let model = api(tcx, "spec::Model")?;
    let assoc = tcx
        .associated_items(model)
        .in_definition_order()
        .find(|item| item.is_type() && item.name().as_str() == "Value")
        .ok_or("missing Model::Value")?
        .def_id;
    let registry = local(tcx, DefKind::Struct, "contracts::Registry")?;
    let declaration = api(tcx, "spec::Declaration")?;
    for field in &tcx.adt_def(registry).non_enum_variant().fields {
        let ty = tcx
            .try_normalize_erasing_regions(env, tcx.type_of(field.did).instantiate_identity())
            .map_err(|_| format!("unresolved registry field {}", field.name))?;
        let ty::Adt(def, args) = ty.kind() else {
            return Err("untyped registry field".into());
        };
        if def.did() != declaration {
            return Err("expected a model declaration".into());
        }
        let t = args.type_at(0);
        let proj = Ty::new_projection(tcx, ty::IsRigid::No, assoc, [t]);
        let resolved = tcx
            .try_normalize_erasing_regions(env, Unnormalized::new_wip(proj))
            .map_err(|_| format!("unresolved Model::Value for {t}"))?;
        models[field.name.as_str()] = json!({"source":name(tcx,t)?, "value":name(tcx,resolved)?});
    }
    Ok(models)
}

#[derive(Copy, Clone, PartialEq)]
enum Source {
    Input(usize),
    Result,
}

/// Follow only direct copies, moves and reborrows. A changed argument or a
/// replacement return operand must fail even when the callee has the same type.
fn assignments(block: &mir::BasicBlockData<'_>, origins: &mut [Option<Source>]) -> Check<()> {
    for statement in &block.statements {
        match &statement.kind {
            StatementKind::StorageLive(id) | StatementKind::StorageDead(id) => {
                origins[id.index()] = None
            }
            StatementKind::Assign(pair) => {
                let (dest, rhs) = &**pair;
                let src = match rhs {
                    Rvalue::Use(op, _) => op.place().and_then(|p| p.as_local()),
                    Rvalue::Ref(_, BorrowKind::Mut { .. }, p)
                        if matches!(p.projection[..], [ProjectionElem::Deref]) =>
                    {
                        Some(p.local)
                    }
                    _ => None,
                }
                .ok_or("unsupported forwarding operation")?;
                let dest = dest.as_local().ok_or("indirect assignment")?;
                origins[dest.index()] = origins[src.index()];
            }
            _ => return Err("unexpected statement in forwarding method".into()),
        }
    }
    Ok(())
}

fn forwarding(body: &mir::Body<'_>) -> Check<DefId> {
    let mut origins = vec![None; body.local_decls.len()];
    for (i, arg) in body.args_iter().enumerate() {
        origins[arg.index()] = Some(Source::Input(i));
    }
    let entry = &body.basic_blocks[mir::START_BLOCK];
    assignments(entry, &mut origins)?;
    let TerminatorKind::Call {
        func,
        args,
        destination,
        target: Some(next),
        unwind: mir::UnwindAction::Continue,
        ..
    } = &entry.terminator.kind
    else {
        return Err("expected a direct returning call".into());
    };
    if args.len() != body.arg_count {
        return Err("wrong arity".into());
    }
    for (i, arg) in args.iter().enumerate() {
        let src = arg
            .node
            .place()
            .and_then(|p| p.as_local())
            .and_then(|id| origins[id.index()]);
        if src != Some(Source::Input(i)) {
            return Err("changed argument or order".into());
        }
    }
    let (callee, generics) = func.const_fn_def().ok_or("indirect dispatch")?;
    if callee.is_local() || !generics.is_empty() {
        return Err("expected an external concrete callee".into());
    }
    origins[destination.as_local().ok_or("indirect result")?.index()] = Some(Source::Result);
    let exit = &body.basic_blocks[*next];
    assignments(exit, &mut origins)?;
    if !matches!(exit.terminator.kind, TerminatorKind::Return)
        || origins[mir::RETURN_PLACE.index()] != Some(Source::Result)
    {
        return Err("expected to return the direct call result".into());
    }
    Ok(callee)
}

pub(super) fn inspect(tcx: TyCtxt<'_>) -> Check<Value> {
    let mut calls = Vec::new();
    let ghost = api(tcx, "spec::contract::Ghost")?;
    let env = TypingEnv::fully_monomorphized();
    for (&trait_id, impls) in tcx.all_local_trait_impls(()) {
        if !trait_id.is_local() || !is_contract(tcx, trait_id) {
            continue;
        }
        let owner = path(tcx, trait_id);
        for &imp in impls {
            if tcx.generics_of(imp).count() != 0 {
                return Err("generic forwarding impl".into());
            }
            let tr = tcx
                .try_normalize_erasing_regions(env, tcx.impl_trait_ref(imp).instantiate_identity())
                .map_err(|_| format!("unresolved impl of {owner}"))?;
            let ty = name(tcx, tr.self_ty())?;
            let dictionary = super::dictionary::Dictionary::read(tcx, trait_id, imp.to_def_id())?;
            for item in tcx.associated_items(imp).in_definition_order() {
                if !item.is_fn() {
                    continue;
                }
                let slot = item.trait_item_def_id().ok_or("missing trait method")?;
                let instance = ty::Instance::try_resolve(tcx, env, slot, tr.args)
                    .map_err(|_| "trait resolution failed")?
                    .ok_or("unresolved trait method")?;
                if instance.def_id() != item.def_id {
                    return Err("inconsistent dispatch".into());
                }
                let body = tcx.optimized_mir(instance.def_id());
                if body
                    .return_ty()
                    .ty_adt_def()
                    .is_some_and(|a| a.did() == ghost)
                {
                    continue;
                }
                let callee = forwarding(body)
                    .map_err(|e| format!("{owner}::{} for {ty}: {e}", item.name()))?;
                let mut exports = tcx
                    .module_children(callee.krate.as_def_id())
                    .iter()
                    .filter(|c| c.vis.is_public() && c.res.opt_def_id() == Some(callee));
                let child = exports.next().ok_or("missing public re-export")?;
                if exports.next().is_some() {
                    return Err("ambiguous public re-export".into());
                }
                let public = format!("{}::{}", tcx.crate_name(callee.krate), child.ident.name);
                let inputs = body
                    .args_iter()
                    .map(|x| name(tcx, body.local_decls[x].ty))
                    .collect::<Check<Vec<_>>>()?;
                calls.push(json!({
                    "traitId":owner, "implId":ty, "method":item.name().as_str(),
                    "contract":dictionary.method(&owner, &ty, item.name().as_str())?,
                    "inputs":inputs, "result":name(tcx,body.return_ty())?,
                    "target":public, "definition":path(tcx,callee),
                }));
            }
        }
    }
    calls.sort_by_cached_key(|c| {
        (
            c["traitId"].to_string(),
            c["implId"].to_string(),
            c["method"].to_string(),
        )
    });
    Ok(json!({"models":models(tcx)?, "calls":calls}))
}
