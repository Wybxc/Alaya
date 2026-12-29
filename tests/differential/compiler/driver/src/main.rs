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
#[derive(serde::Serialize, serde::Deserialize)]
enum Observation {
    Contracts(Value),
    Registry { models: Value, types: Value },
    Borrow(Value),
    Program(Value),
}

fn observe(tcx: TyCtxt<'_>) -> Check<Observation> {
    Ok(
        match tcx.crate_name(rustc_hir::def_id::LOCAL_CRATE).as_str() {
            "contracts" => Observation::Contracts(selection::inspect(tcx)?),
            "model_registry" => Observation::Registry {
                models: registry::models(tcx)?,
                types: selection::models(tcx)?,
            },
            "borrowing" => Observation::Borrow(borrow::inspect(tcx)?),
            name @ ("expressions" | "substitution") => {
                Observation::Program(trees::lower(tcx, name == "substitution")?)
            }
            other => return Err(format!("no compiler fixture for {other}")),
        },
    )
}

fn run() -> Check<ExitCode> {
    if let Some(result) = svr_rustc::wrapper_with_observer(observe) {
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
