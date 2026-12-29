//! Project-only compiler correspondence tests. The public Cargo plugin
//! and libraries neither import this crate nor maintain a list of examples.
#![feature(rustc_private)]
#![forbid(unsafe_code)]

extern crate rustc_ast;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_middle;
extern crate rustc_span;

use std::{env, process::ExitCode};

mod borrow;
mod check;
mod registry;
mod selection;
mod trees;

use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::ty::TyCtxt;
use serde_json::Value;
use svr_rustc::{Check, path};

fn local(tcx: TyCtxt<'_>, kind: DefKind, key: &str) -> Check<DefId> {
    tcx.iter_local_def_id()
        .map(|id| id.to_def_id())
        .find(|&id| tcx.def_kind(id) == kind && path(tcx, id) == key)
        .ok_or_else(|| format!("missing {key}"))
}

// Only this test executable knows which independent observations to collect.
fn observe(tcx: TyCtxt<'_>, report: &mut Value) -> Check<()> {
    match tcx.crate_name(rustc_hir::def_id::LOCAL_CRATE).as_str() {
        "contracts" => report["calls"] = selection::inspect(tcx)?,
        "model_registry" => {
            report["models"] = registry::models(tcx)?;
            report["types"] = selection::models(tcx)?;
        }
        "borrowing" => report["borrow"] = borrow::inspect(tcx)?,
        name @ ("expressions" | "substitution") => {
            report["program"] = trees::lower(tcx, name == "substitution")?;
        }
        other => return Err(format!("no compiler fixture for {other}")),
    }
    Ok(())
}

fn run() -> Check<ExitCode> {
    if let Some(result) = svr_rustc::wrapper(Some(observe)) {
        return result;
    }
    let root = env::current_dir().map_err(|e| e.to_string())?;
    let args = env::args().skip(1).collect::<Vec<_>>();
    match args.as_slice() {
        [] => check::extract(&root)?,
        [package] => check::check_target(&root, package)?,
        _ => return Err("usage: compiler-probe [package]".into()),
    }
    Ok(ExitCode::SUCCESS)
}

fn main() -> ExitCode {
    run().unwrap_or_else(|reason| {
        eprintln!("error: {reason}");
        ExitCode::from(101)
    })
}
