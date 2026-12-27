//! Rust execution and trait hooks used by the joint Cargo command.
mod borrow;
mod check;
mod dictionary;
mod links;
mod registry;
pub(crate) use check::{check_target, contracts, extract};
pub(crate) use links::links;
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

pub(crate) fn collect(tcx: TyCtxt<'_>, adapter: Option<&str>, report: &mut Value) -> Check<()> {
    report["declarations"] = Value::Array(selection::declarations(tcx));
    match adapter {
        Some("contracts") => {
            report["bindings"] = selection::inspect(tcx)?;
            report["models"] = registry::models(tcx)?;
        }
        Some("borrowing") => report["borrow"] = borrow::inspect(tcx)?,
        Some(name @ ("expressions" | "substitution")) => {
            report["program"] = trees::lower(tcx, name == "substitution")?;
        }
        _ => {}
    }
    Ok(())
}
