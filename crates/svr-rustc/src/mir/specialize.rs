//! Combine explicit scalar type arguments with views inferred from a
//! typed operation. Both must agree for every shared parameter. A
//! substitution applies to *all* MIR types, including temporary tuples,
//! raw slice metadata and the local return place. It never changes the
//! CFG, the loan schedule or the generic receiver's operation slot.
use super::{Check, DefId, LocalDefId, T, TyCtxt, mir, ty};
use crate::spec::contract::Environment;
use rustc_middle::ty::{TypeFoldable, TypeFolder, TypeSuperFoldable};
use std::collections::{BTreeMap, HashMap};
use svr_ir::types::TypeArgument;

pub(super) fn argument<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: DefId,
    index: usize,
    value: ty::Ty<'tcx>,
) -> Check<TypeArgument> {
    if !value.is_integral() && !value.is_bool() {
        return Err("specialization requires an integer or bool type".into());
    }
    Ok(TypeArgument {
        index,
        name: tcx.generics_of(def).param_at(index, tcx).name.to_string(),
        model: value.to_string(),
    })
}

// MIR from borrow checking contains live region variables. EarlyBinder
// instantiation cannot visit them. Replace just the chosen scalar parameters
// and leave every region (including loan IDs used by the facts) intact.
struct Scalars<'tcx> {
    tcx: TyCtxt<'tcx>,
    types: BTreeMap<usize, ty::Ty<'tcx>>,
}

impl<'tcx> TypeFolder<TyCtxt<'tcx>> for Scalars<'tcx> {
    fn cx(&self) -> TyCtxt<'tcx> {
        self.tcx
    }

    fn fold_ty(&mut self, t: ty::Ty<'tcx>) -> ty::Ty<'tcx> {
        if let ty::Param(p) = t.kind() {
            self.types.get(&(p.index as usize)).copied().unwrap_or(t)
        } else {
            t.super_fold_with(self)
        }
    }
}

pub(super) fn body<'tcx>(
    tcx: TyCtxt<'tcx>,
    id: LocalDefId,
    body: &mir::Body<'tcx>,
    envs: &HashMap<u32, Environment<'tcx>>,
) -> Check<(Vec<TypeArgument>, Option<mir::Body<'tcx>>)> {
    let mut subst = BTreeMap::new();
    for (name, alias) in crate::spec::contract::specializations(tcx, id) {
        let sig = tcx.generics_of(id);
        let index = (0..sig.count())
            .find(|&i| {
                let param = sig.param_at(i, tcx);
                param.name.as_str() == name
                    && matches!(param.kind, ty::GenericParamDefKind::Type { .. })
            })
            .ok_or_else(|| format!("unknown type parameter {name}"))?;
        let actual = tcx
            .try_normalize_erasing_regions(
                ty::TypingEnv::fully_monomorphized(),
                tcx.type_of(alias).instantiate_identity(),
            )
            .map_err(|_| format!("cannot resolve the specialization of {name}"))?;
        if subst.insert(index, actual).is_some() || envs.contains_key(&(index as u32)) {
            return Err(format!("duplicate or conflicting specialization of {name}"));
        }
    }
    if envs.is_empty() && subst.is_empty() {
        return Ok((Vec::new(), None));
    }
    for block in body.basic_blocks.iter() {
        let T::Call {
            func, destination, ..
        } = &block.terminator.kind
        else {
            continue;
        };
        let Some((method, args)) = func.const_fn_def() else {
            continue;
        };
        if tcx.def_kind(method) != rustc_hir::def::DefKind::AssocFn
            || Some(tcx.parent(method)) != tcx.lang_items().fn_mut_trait()
            || tcx.item_name(method) != rustc_span::sym::call_mut
        {
            continue;
        }
        let ty::Param(receiver) = args.type_at(0).kind() else {
            continue;
        };
        let Some(op) = envs.get(&receiver.index) else {
            continue;
        };
        let ty::Tuple(xs) = args.type_at(1).kind() else {
            return Err("missing FnMut tuple".into());
        };
        if xs.len() != op.inputs.len() {
            return Err("operation input count differs from FnMut".into());
        }
        let output = destination.ty(body, tcx).ty;
        for (actual, model) in xs
            .iter()
            .zip(op.inputs.iter().copied())
            .chain([(output, op.output)])
        {
            if let ty::Param(p) = actual.kind() {
                if envs.contains_key(&p.index)
                    || subst
                        .insert(p.index as usize, model)
                        .is_some_and(|old| old != model)
                {
                    return Err("inconsistent operation type parameters".into());
                }
            } else if actual != model {
                return Err(format!(
                    "operation signature expects {model}, found {actual}"
                ));
            }
        }
    }
    if subst.is_empty() {
        return Ok((Vec::new(), None));
    }
    let report = subst
        .iter()
        .map(|(&i, &model)| argument(tcx, id.to_def_id(), i, model))
        .collect::<Check<Vec<_>>>()?;
    let concrete = body.clone().fold_with(&mut Scalars { tcx, types: subst });
    Ok((report, Some(concrete)))
}
