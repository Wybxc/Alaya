//! Observe a box without recursively expanding the type of its pointee.
//! Only the owned box and Option lang items have these semantics.
use super::{Check, DefId, Field, Ty, TyCtxt, TypingEnv, path, rust_type, ty};
use rustc_middle::ty::TypeVisitableExt;

pub(crate) fn boxed<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<(Ty<'tcx>, bool)> {
    let ty::Adt(def, args) = ty.kind() else {
        return None;
    };
    let nullable = Some(def.did()) == tcx.lang_items().option_type();
    let inner = if nullable { args.type_at(0) } else { ty };
    let ty::Adt(box_def, args) = inner.kind() else {
        return None;
    };
    if !box_def.is_box() {
        return None;
    }
    if args.len() > 1
        && !matches!(args.type_at(1).kind(), ty::Adt(a, _) if path(tcx, a.did()) == "alloc::alloc::Global")
    {
        return None;
    }
    Some((args.type_at(0), nullable))
}

pub(super) fn nominal<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Check<String> {
    match ty.kind() {
        ty::Adt(def, args) => {
            let mut name = crate::identity(tcx, def.did()).to_string();
            for arg in args.iter() {
                let Some(inner) = arg.as_type() else {
                    return Err("unsupported non-type box parameter".into());
                };
                name.push_str(&format!("<{}>", nominal(tcx, inner)?));
            }
            Ok(name)
        }
        ty::Param(p) => Ok(format!("param{}", p.index)),
        ty::Bool | ty::Int(_) | ty::Uint(_) => Ok(ty.to_string()),
        _ => Err(format!("unsupported boxed object {ty}")),
    }
}

/// A generic pointer operation can depend on a fixed prefix without
/// inspecting, copying or assuming any layout for the remaining fields.
pub(super) fn fields<'tcx>(
    tcx: TyCtxt<'tcx>,
    inner: Ty<'tcx>,
) -> Check<(Option<DefId>, Vec<Option<Field>>)> {
    let ty::Adt(def, args) = inner.kind() else {
        return Ok((None, vec![]));
    };
    if !def.is_struct() || def.repr().packed() || def.has_dtor(tcx) {
        return Err("expected a naturally aligned box with structural drop".into());
    }
    let info = if inner.has_non_region_param() {
        None
    } else {
        Some(
            tcx.layout_of(TypingEnv::fully_monomorphized().as_query_input(inner))
                .map_err(|_| format!("unknown pointee layout {inner}"))?,
        )
    };
    let mut fields = Vec::new();
    for (i, f) in def.non_enum_variant().fields.iter().enumerate() {
        let offset = if let Some(layout) = info {
            layout.fields.offset(i).bytes()
        } else if i == 0 && def.repr().c() {
            0
        } else {
            fields.push(None);
            continue;
        };
        let ty = tcx
            .try_normalize_erasing_regions(TypingEnv::fully_monomorphized(), f.ty(tcx, args))
            .map_err(|_| format!("cannot normalize a field of {inner}"))?;
        if boxed(tcx, ty).is_none() && !ty.is_integral() && !ty.is_bool() {
            fields.push(None);
            continue;
        }
        fields.push(Some(Field {
            offset,
            ty: rust_type(tcx, ty)?,
        }));
    }
    Ok((Some(def.did()), fields))
}
