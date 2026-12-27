//! Rust execution and trait hooks used by the joint Cargo command.
mod borrow;
mod check;
pub(crate) use check::{check_target, extract};
mod selection;
mod trees;

use crate::{Check, path};
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::ty::TyCtxt;
use serde_json::Value;

fn local(tcx: TyCtxt<'_>, kind: DefKind, key: &str) -> Check<DefId> {
    tcx.iter_local_def_id()
        .map(|id| id.to_def_id())
        .find(|&id| tcx.def_kind(id) == kind && path(tcx, id) == key)
        .ok_or_else(|| format!("missing {key}"))
}

pub(crate) fn collect(tcx: TyCtxt<'_>, krate: &str, report: &mut Value) -> Check<()> {
    if krate == "svr_spec" {
        report["bindings"] = selection::inspect(tcx)?;
    }
    if krate == "svr_borrow" {
        report["borrow"] = borrow::inspect(tcx)?;
    }
    if matches!(krate, "svr_runtime" | "svr_transform") {
        report["program"] = trees::lower(tcx, krate == "svr_transform")?;
    }
    Ok(())
}
