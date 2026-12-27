//! Rust execution and trait hooks used by the joint Cargo command.
mod borrow;
mod check;
mod links;
pub(crate) use check::{check_target, contracts, extract};
pub(crate) use links::links;
mod selection;
mod trees;

use crate::{Check, path};
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::ty::TyCtxt;
use serde_json::Value;
use std::{env, path::PathBuf};

fn local(tcx: TyCtxt<'_>, kind: DefKind, key: &str) -> Check<DefId> {
    tcx.iter_local_def_id()
        .map(|id| id.to_def_id())
        .find(|&id| tcx.def_kind(id) == kind && path(tcx, id) == key)
        .ok_or_else(|| format!("missing {key}"))
}

pub(crate) fn collect(tcx: TyCtxt<'_>, krate: &str, report: &mut Value) -> Check<()> {
    report["declarations"] = Value::Array(selection::declarations(tcx));
    // Examples have ordinary crate names. Never use them alone to select
    // a verification project in a downstream workspace.
    let Some(examples) = env::var_os("ALAYA_EXAMPLES") else {
        return Ok(());
    };
    let expected = PathBuf::from(examples).join(krate);
    if env::var_os("CARGO_MANIFEST_DIR").as_deref() != Some(expected.as_os_str())
        || env::var_os("CARGO_BIN_NAME").is_some()
    {
        return Ok(());
    }
    if krate == "contracts" {
        report["bindings"] = selection::inspect(tcx)?;
    }
    if krate == "borrowing" {
        report["borrow"] = borrow::inspect(tcx)?;
    }
    if matches!(krate, "expressions" | "substitution") {
        report["program"] = trees::lower(tcx, krate == "substitution")?;
    }
    Ok(())
}
