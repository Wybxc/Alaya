//! Read only the constants in the model descriptor vocabulary. Rustc
//! evaluates trait projections and substitutions, including generic ones.
use super::local;
use rustc_hir::def::DefKind;
use rustc_middle::{
    mir::interpret::GlobalId,
    ty::{self, TyCtxt, TypingEnv},
};
use serde_json::{Value, json};
use svr_rustc::{Check, path};

pub(super) fn models(tcx: TyCtxt<'_>) -> Check<Value> {
    let id = local(tcx, DefKind::Const, "model_registry::MODELS")?;
    let ty = tcx.type_of(id).instantiate_identity().skip_norm_wip();
    let registry = local(tcx, DefKind::Struct, "model_registry::Registry")?;
    if !matches!(ty.kind(), ty::Adt(adt, _) if adt.did() == registry) {
        return Err("MODELS must be the typed model registry".into());
    }
    let cid = GlobalId {
        instance: ty::Instance::mono(tcx, id),
        promoted: None,
    };
    let valtree = tcx
        .const_eval_global_id_for_typeck(TypingEnv::fully_monomorphized(), cid, tcx.def_span(id))
        .map_err(|_| "could not evaluate the model registry")?
        .map_err(|t| format!("unsupported constant in the model registry: {t}"))?;
    descriptor(tcx, ty::Value { ty, valtree })
}

fn descriptor<'tcx>(tcx: TyCtxt<'tcx>, value: ty::Value<'tcx>) -> Check<Value> {
    let field = |c: &ty::Const<'tcx>| {
        descriptor(tcx, c.try_to_value().ok_or("unresolved model descriptor")?)
    };
    if let Some(bytes) = value.try_to_raw_bytes(tcx) {
        return Ok(json!(
            std::str::from_utf8(bytes).map_err(|e| e.to_string())?
        ));
    }
    if let Some(n) = value.try_to_target_usize(tcx) {
        return Ok(json!(n));
    }
    let adt = match value.ty.kind() {
        ty::Ref(_, ty, _) => return descriptor(tcx, ty::Value { ty, ..value }),
        ty::Slice(_) => {
            return Ok(Value::Array(
                value.to_branch().iter().map(field).collect::<Check<_>>()?,
            ));
        }
        ty::Adt(adt, _) => adt,
        _ => return Err(format!("unsupported model descriptor {}", value.ty)),
    };
    let kind = path(tcx, adt.did());
    if !matches!(
        kind.as_str(),
        "model_registry::Registry"
            | "alaya::spec::Declaration"
            | "alaya::spec::Shape"
            | "alaya::spec::Projection"
            | "alaya::spec::Ownership"
            | "alaya::spec::Case"
    ) {
        return Err(format!("unexpected model descriptor {kind}"));
    }
    let data = value.destructure_adt_const();
    let variant = adt.variant(data.variant);
    let tag = variant.name.as_str();
    // Shape::Named is serialized as its catalog name.
    if kind == "alaya::spec::Shape" && tag == "Named" {
        let [name] = data.fields else {
            return Err("malformed named sort".into());
        };
        return field(name);
    }
    let mut fields = json!({});
    for (f, c) in variant.fields.iter().zip(data.fields) {
        let key = match f.name.as_str() {
            "source" if kind == "alaya::spec::Declaration" => continue, // PhantomData
            "field_loan" => "fieldLoan",
            "pair_loan" => "pairLoan",
            name => name,
        };
        fields[key] = field(c)?;
    }
    if !adt.is_enum() {
        Ok(fields)
    } else if data.fields.is_empty() {
        Ok(json!(tag.to_lowercase()))
    } else {
        Ok(json!({(tag.to_lowercase()):fields}))
    }
}
