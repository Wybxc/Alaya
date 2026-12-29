//! Discover executable definitions independently of optional contracts.
//! Only called bodies are taken from implicitly selected dependencies.
use crate::inline;
use crate::{Check, borrowck, identity, label, spec::contract};
use rustc_hir::{
    PatKind,
    def::DefKind,
    def_id::{DefId, LocalDefId},
};
use rustc_middle::ty::TyCtxt;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use svr_ir::{cfg::Statement, types::Expr as Scalar, wire::FunctionSite};

fn descriptor(tcx: TyCtxt<'_>, id: LocalDefId) -> bool {
    let parent = tcx.local_parent(id);
    if tcx.is_automatically_derived(parent.to_def_id()) {
        return true;
    }
    // Code generated to describe a proof, model or ghost law has no
    // executable Rust counterpart. Do not filter by a user-chosen name.
    let span = tcx.def_ident_span(id).unwrap_or_else(|| tcx.def_span(id));
    if matches!(
        span.ctxt().outer_expn_data().kind,
        rustc_span::hygiene::ExpnKind::AstPass(rustc_span::hygiene::AstPass::TestHarness)
    ) {
        return true;
    }
    crate::generated_by(tcx, id, &["logic", "goal", "module", "model", "predicate"])
}

pub(crate) fn collect(
    tcx: TyCtxt<'_>,
    report: &mut Value,
    requested: Option<&BTreeSet<String>>,
) -> Check<()> {
    let mut bodies = borrowck::take();
    let guarantees = crate::declarations::guarantees(tcx)?;
    let helpers: HashMap<_, _> = contract::functions(tcx)?.into_iter().collect();
    let mut scripts = inline::scripts(tcx)?;
    let mut pending = VecDeque::new();
    let mut visited = HashSet::new();
    let mut obligations = vec![];
    let mut functions = vec![];
    let mut ids = vec![];
    let mut external = BTreeMap::new();
    let mut sites = BTreeMap::new();
    let mut proof_sites = BTreeMap::new();
    for id in tcx.hir_body_owners() {
        if !matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn)
            || helpers.values().any(|&h| h == id)
            || (descriptor(tcx, id) && !guarantees.contains_key(&id.to_def_id()))
        {
            continue;
        }
        let key = identity(tcx, id.to_def_id());
        if !report["math_ids"][&key].is_null() {
            continue;
        }
        if requested.is_none_or(|items| items.contains(&key)) {
            pending.push_back(id);
        }
    }
    while let Some(id) = pending.pop_front() {
        if !visited.insert(id) {
            continue;
        }
        let def = id.to_def_id();
        let name = label(tcx, def);
        let helper = helpers.get(&def);
        let method = guarantees.get(&def);
        let has_proof = scripts.values().any(|s| s.owner == id);
        let mut obligation =
            json!({"name":name,"contract":helper.is_some() || method.is_some(),"proof":has_proof});
        let snapshot = if tcx.generics_of(id).count() != 0 {
            Err("generic Rust bodies require monomorphization".to_string())
        } else {
            bodies
                .remove(&id)
                .unwrap_or_else(|| Err("missing borrow-checked MIR".into()))
        };
        let mut body = match snapshot {
            Ok(body) => body,
            Err(why) => {
                obligation["status"] = json!("Unsupported");
                obligation["reason"] = json!(why);
                obligations.push(obligation);
                continue;
            }
        };
        let mut names = Vec::new();
        if let Some(h) = helper {
            let c = contract::read(
                tcx,
                *h,
                &body.args,
                &body.result,
                body.function.body.returns_ref,
            )
            .map_err(|e| format!("{name}: {e}"))?;
            body.function.requires = c.requires;
            body.function.ensures = c.ensures;
            body.function.using = c.using;
            names = c.names;
        } else {
            for (i, (param, ty)) in tcx
                .hir_body_owned_by(id)
                .params
                .iter()
                .zip(&body.args)
                .enumerate()
            {
                let n = match param.pat.kind {
                    PatKind::Binding(_, _, ident, _) => ident.name.to_string(),
                    _ => format!("arg{i}"),
                };
                ty.labels(&n, &mut names);
            }
        }
        if let Some(guarantee) = method {
            if helper.is_some() {
                return Err(format!("{name}: method guarantees belong to the trait"));
            }
            body.function.ensures = guarantee
                .apply(&body.args, &body.result, &body.function.body)
                .map_err(|e| format!("{name}: {e}"))?;
        }
        let mut proofs = Vec::new();
        let mut marks = Vec::new();
        for mut site in body.markers {
            let script = scripts
                .remove(&site.key)
                .filter(|s| s.owner == id)
                .ok_or_else(|| {
                    format!(
                        "{name}: missing or ambiguous proof! marker at bb{}[{}]",
                        site.block, site.index
                    )
                })?;
            let mut location = script.location.clone();
            location["point"] = json!([site.block, site.index]);
            body.function.body.blocks[site.block].statements[site.index] =
                Statement::Marker(proofs.len(), std::mem::take(&mut site.visible));
            let proof = inline::bind(&site, &script).map_err(|e| {
                format!(
                    "{name} proof! at {}:{}:{}: {e}",
                    location["file"].as_str().unwrap_or_default(),
                    location["line"],
                    location["column"]
                )
            })?;
            proofs.push(proof);
            marks.push(location);
        }
        if scripts.values().any(|s| s.owner == id) {
            return Err(format!("{name}: proof! has no unique executable MIR point"));
        }
        body.function.proofs = proofs;
        if !marks.is_empty() {
            proof_sites.insert(name.clone(), marks);
        }
        for callee in body.calls {
            if let Some(local) = callee.as_local() {
                pending.push_back(local);
            } else {
                external.insert(identity(tcx, callee), label(tcx, callee));
            }
        }
        for expr in body.function.references() {
            let Scalar::Logic((key, path), _) = expr else {
                unreachable!()
            };
            let id = key.as_ref().ok_or("missing predicate identity")?;
            if report["math_ids"][id] == *path {
                *key = None;
            } else {
                external.insert(id.clone(), path.clone());
            }
        }
        if let Some(site) = capture(tcx, def, names) {
            sites.insert(name, site);
        }
        obligation["status"] = json!("Pending");
        obligations.push(obligation);
        ids.push(identity(tcx, def));
        functions.push(body.function);
    }
    if requested.is_none() && scripts.values().any(|s| !visited.contains(&s.owner)) {
        return Err("proof! must occur in a verified Rust function body".into());
    }
    if !ids.is_empty() {
        report["function_ids"] = json!(ids);
    }
    if !external.is_empty() {
        report["external_functions"] = json!(external);
    }
    report["functions"] = serde_json::to_value(functions).map_err(|e| e.to_string())?;
    report["obligations"] = Value::Array(obligations);
    report["function_sites"] = json!(sites);
    report["proof_sites"] = json!(proof_sites);
    Ok(())
}

fn capture(tcx: TyCtxt<'_>, id: DefId, inputs: Vec<String>) -> Option<FunctionSite> {
    let ident = tcx.def_ident_span(id)?;
    let (src, line, column, _, _) = tcx.sess.source_map().span_to_location_info(ident);
    let src = src?;
    Some(FunctionSite {
        file: src.name.prefer_local_unconditionally().to_string(),
        text: src.get_line(line.checked_sub(1)?)?.into_owned(),
        line,
        column,
        inputs,
    })
}
