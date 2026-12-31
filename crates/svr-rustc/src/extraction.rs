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
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::path::PathBuf;
use svr_ir::{
    contract::{Correctness, PredicateSource},
    extraction::{
        DefinitionId, ExtractedFunction, ExtractionReport, FunctionSite, Obligation, ProofLocation,
        Status,
    },
};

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
    krate: String,
    test: bool,
    manifest_path: PathBuf,
    requested: Option<&BTreeSet<DefinitionId>>,
) -> Check<ExtractionReport> {
    let (mut books, math) = crate::hir::sources(tcx)?;
    let math_ids: BTreeMap<_, _> = math.iter().map(|d| (d.identity, &d.source.item)).collect();
    let mut bodies = borrowck::take();
    let guarantees = crate::declarations::guarantees(tcx)?;
    let helpers: HashMap<_, _> = contract::functions(tcx)?.into_iter().collect();
    let mut scripts = inline::scripts(tcx)?;
    let total: HashSet<_> = tcx
        .iter_local_def_id()
        .filter_map(|id| contract::total_owner(tcx, id))
        .collect();
    // A predicate marker has no executable result, unlike the typed
    // helper checking the fixed clauses. Join them by owner and ABI slot.
    let mut resources = HashMap::new();
    let mut resource_ids = HashSet::new();
    for id in tcx.iter_local_def_id() {
        if let Some(i) = contract::resource_index(tcx, id) {
            let key = (tcx.parent(id.to_def_id()), i);
            resource_ids.insert(id);
            let body = bodies.remove(&id).ok_or("missing operation metadata")??;
            let [site] = body.markers.as_slice() else {
                return Err("expected one operation contract marker".into());
            };
            let script = scripts
                .remove(&site.key)
                .filter(|s| s.owner == id)
                .ok_or("unresolved operation contract")?;
            if resources
                .insert(key, inline::operation(tcx, site, &script)?)
                .is_some()
            {
                return Err("duplicate operation predicate".into());
            }
        }
    }
    let mut operations = HashMap::new();
    for id in tcx.iter_local_def_id() {
        if let Some(i) = contract::operation_index(tcx, id) {
            let key = (tcx.parent(id.to_def_id()), i);
            let predicate = resources.remove(&key);
            if operations
                .insert(
                    key,
                    contract::OperationSource {
                        id,
                        predicate,
                        total: total.contains(&id.to_def_id()),
                    },
                )
                .is_some()
            {
                return Err("duplicate operation contract".into());
            }
        }
    }
    if !resources.is_empty() {
        return Err("operation predicate without a typed signature".into());
    }
    let mut pending = VecDeque::new();
    let mut visited = HashSet::new();
    let mut obligations = vec![];
    let mut functions = vec![];
    let mut external = BTreeMap::new();
    let mut sites = BTreeMap::new();
    let mut proof_sites = BTreeMap::new();
    for id in tcx.hir_body_owners() {
        if !matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn)
            || helpers.values().any(|&h| h == id)
            || operations.values().any(|h| h.id == id)
            || resource_ids.contains(&id)
            || (descriptor(tcx, id) && !guarantees.contains_key(&id.to_def_id()))
        {
            continue;
        }
        let key = identity(tcx, id.to_def_id());
        if math_ids.contains_key(&key) {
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
        let requested = if total.contains(&def) {
            Correctness::Total
        } else {
            Correctness::Partial
        };
        let obligation = |status| Obligation {
            requested,
            name: name.clone(),
            contract: helper.is_some() || method.is_some() || total.contains(&def),
            proof: has_proof,
            status,
        };
        let snapshot = bodies.remove(&id).unwrap_or_else(|| {
            if tcx.generics_of(id).count() == 0 {
                Err("missing borrow-checked MIR".into())
            } else {
                Err("generic Rust bodies require a supported type interpretation".into())
            }
        });
        let mut body = match snapshot {
            Ok(body) => body,
            Err(why) => {
                obligations.push(obligation(Status::Unsupported { reason: why }));
                continue;
            }
        };
        body.function.contract.correctness = requested;
        body.function.operations =
            contract::operations(tcx, def, &operations).map_err(|e| format!("{name}: {e}"))?;
        let mut names = Vec::new();
        if let Some(h) = helper {
            let c = contract::read(
                tcx,
                *h,
                &body.args,
                &body.result,
                &body.function.body.signature,
            )
            .map_err(|e| format!("{name}: {e}"))?;
            body.function.contract.requires = c.requires;
            body.function.contract.ensures = c.ensures;
            body.function.annotations.using = c.using;
            body.function.annotations.decreases = c.decreases;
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
            body.function.contract.ensures = guarantee
                .apply(&body.args, &body.result, &body.function.body)
                .map_err(|e| format!("{name}: {e}"))?;
        }
        let mut inline_proofs = inline::LocalProofs::new(&krate, identity(tcx, def));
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
            let point = [site.block, site.index];
            let proof = inline::bind(tcx, &mut site, &script, &mut inline_proofs).map_err(|e| {
                let loc = &script.location;
                format!(
                    "{name} proof! at {}:{}:{}: {e}",
                    loc.file, loc.line, loc.column
                )
            })?;
            proofs.push(proof);
            marks.push(ProofLocation {
                point,
                source: script.location,
            });
        }
        if scripts.values().any(|s| s.owner == id) {
            return Err(format!("{name}: proof! has no unique executable MIR point"));
        }
        books.extend(inline_proofs.source());
        body.function.annotations.proofs = proofs;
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
        let contracts = std::iter::once(&body.function.contract)
            .chain(body.function.operations.iter().map(|(_, s)| &s.contract));
        for clause in contracts.flat_map(|c| c.requires.iter().chain(&c.ensures)) {
            clause.visit_predicates(&mut |source| {
                if let PredicateSource::Item { identity, path } = source
                    && math_ids.get(identity).copied() != Some(path)
                {
                    external.insert(*identity, path.clone());
                }
            });
        }
        if let Some(site) = capture(tcx, def, names) {
            sites.insert(name.clone(), site);
        }
        let mut item = obligation(Status::Pending);
        item.contract |= body.function.annotations.predicate_contract().is_some();
        obligations.push(item);
        functions.push(ExtractedFunction {
            identity: identity(tcx, def),
            function: body.function,
            specialization: body.specialization,
        });
    }
    if requested.is_none() && scripts.values().any(|s| !visited.contains(&s.owner)) {
        return Err("proof! must occur in a verified Rust function body".into());
    }
    Ok(ExtractionReport {
        krate,
        test,
        manifest_path,
        books,
        math,
        declarations: crate::declarations::collect(tcx),
        obligations,
        functions,
        external_functions: external,
        function_sites: sites,
        proof_sites,
    })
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
