//! Collect before rustc steals MIR for optimization. Only owned data crosses
//! the query boundary. The ordinary borrow checker remains authoritative.
use super::mir::{self, Body};
use crate::Check;
use rustc_borrowck::consumers::{ConsumerOptions, get_bodies_with_borrowck_facts};
use rustc_hir::{def::DefKind, def_id::LocalDefId};
use rustc_interface::interface::Config;
use std::{
    collections::HashMap,
    sync::{LazyLock, Mutex},
};

type Bodies = HashMap<LocalDefId, Check<Body>>;
static BODIES: LazyLock<Mutex<Bodies>> = LazyLock::new(Default::default);

pub(crate) fn take() -> Bodies {
    std::mem::take(&mut *BODIES.lock().unwrap())
}

pub(crate) fn install(config: &mut Config) {
    // Every selected invocation needs its own facts, including warm Cargo builds.
    config.opts.incremental = None;
    config.override_queries = Some(|_, providers| {
        providers.queries.mir_borrowck = |tcx, root| {
            let mut original = rustc_middle::query::Providers::default();
            rustc_borrowck::provide(&mut original);
            let checked = (original.mir_borrowck)(tcx, root)?;
            if matches!(tcx.def_kind(root), DefKind::Fn | DefKind::AssocFn)
                && (tcx.generics_of(root).count() == 0
                    || tcx
                        .fn_sig(root)
                        .instantiate_identity()
                        .skip_binder()
                        .inputs_and_output
                        .iter()
                        .any(|ty| crate::layout::boxed(tcx, ty.peel_refs()).is_some()))
            {
                let mut snapshots = get_bodies_with_borrowck_facts(
                    tcx,
                    root,
                    ConsumerOptions::RegionInferenceContext,
                );
                if let Some(facts) = snapshots.remove(&root) {
                    let body = mir::capture(tcx, root, &facts);
                    BODIES.lock().unwrap().insert(root, body);
                }
            }
            Ok(checked)
        };
    });
}
