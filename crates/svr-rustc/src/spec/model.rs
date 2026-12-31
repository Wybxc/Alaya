//! Bind a ghost projection to the actual Model implementation selected
//! by rustc. A matching method name or associated sort is insufficient.
use crate::layout::Shape;
use crate::{Check, path};
use rustc_hir::{Expr, def_id::DefId};
use rustc_middle::{
    mir::interpret::GlobalId,
    ty::{self, TyCtxt, TypeckResults, TypingEnv},
};

#[derive(PartialEq, Eq)]
enum View {
    Integer,
    Newtype,
}

fn view(tcx: TyCtxt<'_>, implementation: DefId) -> Check<View> {
    if tcx.generics_of(implementation).count() != 0 {
        return Err("expected a monomorphic model".into());
    }
    let items = tcx.associated_items(implementation);
    let item = |name: &str| {
        items
            .in_definition_order()
            .find(|a| a.name().as_str() == name)
            .map(|a| a.def_id)
            .ok_or_else(|| format!("missing Model::{name}"))
    };
    let value = tcx
        .try_normalize_erasing_regions(
            TypingEnv::fully_monomorphized(),
            tcx.type_of(item("Value")?).instantiate_identity(),
        )
        .map_err(|_| "could not resolve Model::Value")?;
    if !matches!(value.kind(), ty::Adt(def, _) if path(tcx, def.did()) == "alaya::spec::math::Int")
    {
        return Err("expected Model::Value = Int".into());
    }
    let id = item("VIEW")?;
    let ty = tcx.type_of(id).instantiate_identity().skip_norm_wip();
    let ty::Adt(adt, _) = ty.kind() else {
        return Err("invalid Model::VIEW".into());
    };
    if !adt.is_enum() || path(tcx, adt.did()) != "alaya::spec::Projection" {
        return Err("invalid Model::VIEW".into());
    }
    let key = GlobalId {
        instance: ty::Instance::mono(tcx, id),
        promoted: None,
    };
    let Ok(Ok(valtree)) = tcx.const_eval_global_id_for_typeck(
        TypingEnv::fully_monomorphized(),
        key,
        tcx.def_span(id),
    ) else {
        return Err("cannot evaluate Model::VIEW".into());
    };
    let data = ty::Value { ty, valtree }.destructure_adt_const();
    match adt.variant(data.variant).name.as_str() {
        "Integer" => Ok(View::Integer),
        "Newtype" => Ok(View::Newtype),
        _ => Err("unsupported Model::VIEW for integer projection".into()),
    }
}

pub(crate) fn is_integer_newtype(tcx: TyCtxt<'_>, implementation: DefId) -> bool {
    let ty = tcx
        .type_of(implementation)
        .instantiate_identity()
        .skip_norm_wip();
    matches!(ty.kind(), ty::Adt(adt, args) if adt.is_struct() && args.is_empty())
        && matches!(Shape::of(tcx, ty), Ok(Shape::Newtype(..)))
        && view(tcx, implementation) == Ok(View::Newtype)
}

pub(super) fn projection<'tcx>(
    tcx: TyCtxt<'tcx>,
    types: &TypeckResults<'tcx>,
    call: &Expr<'tcx>,
    receiver: &Expr<'tcx>,
) -> Check<()> {
    let marker = types
        .type_dependent_def_id(call.hir_id)
        .filter(|&id| path(tcx, id) == "alaya::spec::contract::IntegerModel::model")
        .ok_or("expected the ghost Model projection, not an executable method")?;
    let ty = match types.expr_ty(receiver).kind() {
        ty::Ref(_, inner, m) if !m.is_mut() && crate::layout::atomic(tcx, inner).is_some() => inner,
        _ => types.expr_ty(receiver),
    };
    let args = types.node_args(call.hir_id);
    if args.len() != 1 || args.type_at(0) != ty {
        return Err("a model projection must use the receiver's own type".into());
    }
    // Follow the supertrait carried by the resolved marker, including for
    // a private field in a dependency. Never execute a projection body.
    let model = tcx
        .explicit_super_clauses_of(tcx.parent(marker))
        .skip_binder()
        .iter()
        .filter_map(|(c, _)| c.as_trait_clause().map(|p| p.def_id()))
        .find(|&id| path(tcx, id) == "alaya::spec::Model")
        .ok_or("missing Model supertrait")?;
    let slot = tcx
        .associated_items(model)
        .in_definition_order()
        .find(|a| a.name().as_str() == "VIEW")
        .ok_or("missing Model::VIEW")?
        .def_id;
    let selected = ty::Instance::try_resolve(tcx, TypingEnv::fully_monomorphized(), slot, args)
        .map_err(|_| "cannot select Model implementation")?
        .ok_or("unresolved Model implementation")?;
    let projection = view(tcx, tcx.parent(selected.def_id()))?;
    match (Shape::of(tcx, ty)?, projection) {
        (Shape::Int { .. }, View::Integer) | (Shape::Newtype(..), View::Newtype) => Ok(()),
        _ => Err(format!("Model::VIEW does not match the layout of {ty}")),
    }
}
