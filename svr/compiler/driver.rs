//! Pinned compiler adapter for SVR's concrete model requests and forwarding impls.
#![feature(rustc_private)]
#![forbid(unsafe_code)]

extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;

use rustc_driver::{Callbacks, Compilation};
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_interface::interface::Compiler;
use rustc_middle::{
    mir::{self, BorrowKind, ProjectionElem, Rvalue, StatementKind, TerminatorKind},
    ty::{self, Ty, TyCtxt, TypingEnv, Unnormalized},
};
use std::{
    env, fs,
    process::{Command, ExitCode},
};

type Check<T> = Result<T, String>;

/// Compare DefIds inside rustc. Only carry names of named items across sessions.
fn path(tcx: TyCtxt<'_>, id: DefId) -> String {
    let mut text = tcx.crate_name(id.krate).to_string();
    for component in &tcx.def_path(id).data {
        if let Some(name) = component.data.get_opt_name() {
            text.push_str("::");
            text.push_str(name.as_str());
        }
    }
    text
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

fn local(tcx: TyCtxt<'_>, kind: DefKind, key: &str) -> Check<DefId> {
    tcx.iter_local_def_id()
        .map(|id| id.to_def_id())
        .find(|&id| tcx.def_kind(id) == kind && path(tcx, id) == key)
        .ok_or_else(|| format!("missing {key}"))
}

fn models(tcx: TyCtxt<'_>, lines: &mut Vec<String>) -> Check<()> {
    let env = TypingEnv::fully_monomorphized();
    let model = local(tcx, DefKind::Trait, "svr_spec::Model")?;
    let assoc = tcx
        .associated_items(model)
        .in_definition_order()
        .find(|item| item.is_type() && item.name().as_str() == "Value")
        .ok_or("missing Model::Value")?
        .def_id;
    let registry = local(tcx, DefKind::Struct, "svr_spec::Registry")?;
    let declaration = local(tcx, DefKind::Struct, "svr_spec::Declaration")?;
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
        lines.push(format!(
            "model\t{}\t{}\t{}",
            field.name,
            name(tcx, t)?,
            name(tcx, resolved)?
        ));
    }
    Ok(())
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

fn inspect(tcx: TyCtxt<'_>) -> Check<Vec<String>> {
    let mut lines = Vec::new();
    models(tcx, &mut lines)?;
    let env = TypingEnv::fully_monomorphized();
    for (&trait_id, impls) in tcx.all_local_trait_impls(()) {
        if !trait_id.is_local()
            || !tcx
                .associated_items(trait_id)
                .in_definition_order()
                .any(|a| a.name().as_str() == "__SVR_IMPL")
        {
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
                    .is_some_and(|a| path(tcx, a.did()) == "svr_spec::contract::Ghost")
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
                    .collect::<Check<Vec<_>>>()?
                    .join(",");
                let result = name(tcx, body.return_ty())?;
                lines.push(format!(
                    "call\t{owner}\t{ty}\t{}\t{inputs}->{result}\t{public}\t{}",
                    item.name(),
                    path(tcx, callee)
                ));
            }
        }
    }
    lines.sort();
    Ok(lines)
}

struct Inspect;

impl Callbacks for Inspect {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let result = inspect(tcx).and_then(|lines| {
            let out = env::var_os("SVR_REPORT").ok_or("missing SVR_REPORT")?;
            fs::write(out, lines.join("\n") + "\n").map_err(|e| e.to_string())
        });
        if let Err(message) = result {
            tcx.dcx().err(format!("SVR compiler binding: {message}"));
            return Compilation::Stop;
        }
        Compilation::Continue
    }
}

fn main() -> ExitCode {
    // RUSTC_WORKSPACE_WRAPPER passes rustc as argv[1].
    let args: Vec<_> = env::args().skip(1).collect();
    if !args.windows(2).any(|a| a == ["--crate-name", "svr_spec"]) {
        let status = Command::new(&args[0]).args(&args[1..]).status().unwrap();
        return ExitCode::from(status.code().unwrap_or(1) as u8);
    }
    rustc_driver::catch_with_exit_code(|| rustc_driver::compiler_entrypoint(&args, &mut Inspect))
}
