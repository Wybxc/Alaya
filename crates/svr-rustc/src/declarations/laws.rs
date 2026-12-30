//! Associated theorem modules and their rustc-selected interpretations.
use super::{Check, DefId, TyCtxt, literal, path, ty};
use alaya_elab::source::{Associated, BookSource};

pub(crate) fn owner(tcx: TyCtxt<'_>, implementation: DefId, trait_id: DefId) -> Check<String> {
    let t = tcx
        .type_of(implementation)
        .instantiate_identity()
        .skip_norm_wip();
    let ty::Adt(def, args) = t.kind() else {
        return Err("associated laws need a named type".into());
    };
    if !args.is_empty() || def.did().krate != implementation.krate {
        return Err("associated laws need a local, concrete type".into());
    }
    Ok(format!(
        "{}::{}",
        path(tcx, def.did()),
        tcx.item_name(trait_id)
    ))
}

/// Always obtain signatures from the original trait, even when a concrete
/// implementation overrides a default constant. Read the selected definitions
/// afresh when checking a client against a previously published book.
pub(crate) fn binding(tcx: TyCtxt<'_>, id: DefId, trait_id: DefId) -> Check<Associated> {
    let signatures = serde_json::from_str(&literal(tcx, trait_id, "__ALAYA_STATEMENTS")?)
        .map_err(|e| format!("invalid associated law signatures: {e}"))?;
    let sort = tcx
        .associated_items(id)
        .in_definition_order()
        .find(|a| a.is_type() && a.name().as_str() == "Value")
        .ok_or("missing mathematical Value")?;
    let t = tcx
        .type_of(sort.def_id)
        .instantiate_identity()
        .skip_norm_wip();
    let ty::Adt(def, _) = t.kind() else {
        return Err("expected a mathematical sort".into());
    };
    let value = match path(tcx, def.did()).as_str() {
        "alaya::spec::math::Int" => "Int",
        "alaya::spec::math::Nat" => "Nat",
        _ => return Err("expected mathematical Int or Nat".into()),
    };
    let members = serde_json::from_str(&literal(tcx, id, "__ALAYA_DEFINITIONS")?)
        .map_err(|e| format!("invalid ghost definitions: {e}"))?;
    Ok(Associated {
        signatures,
        value: value.to_owned(),
        members,
    })
}

pub(crate) fn laws(tcx: TyCtxt<'_>, books: &mut Vec<BookSource>) -> Check<()> {
    let mut found = Vec::new();
    for (&trait_id, impls) in tcx.all_local_trait_impls(()) {
        if !tcx
            .associated_items(trait_id)
            .in_definition_order()
            .any(|a| a.name().as_str() == "__ALAYA_STATEMENTS")
        {
            continue;
        }
        for &imp in impls {
            let id = imp.to_def_id();
            let module = owner(tcx, id, trait_id)?;
            found.push(BookSource {
                local: Default::default(),
                item: format!("{module}::BOOK"),
                module: tcx.item_name(trait_id).to_string(),
                file: literal(tcx, id, "__ALAYA_FILE")?,
                text: literal(tcx, id, "__ALAYA_PROOFS")?,
                definitions: vec![],
                associated: Some(binding(tcx, id, trait_id)?),
            });
        }
    }
    found.sort_by(|a, b| a.item.cmp(&b.item));
    books.extend(found);
    Ok(())
}
