//! Project-only compiler correspondence tests. The public Cargo plugin
//! and libraries neither import this crate nor maintain a list of examples.
#![feature(rustc_private)]
#![forbid(unsafe_code)]

extern crate rustc_ast;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_middle;
extern crate rustc_span;

use cargo_alaya::{
    project::Workspace,
    session::{Session, nightly},
};
use std::{path::Path, process::ExitCode};

struct Project;
mod borrow;
mod check;
mod dictionary;
mod registry;
mod selection;
mod trees;

use cargo_alaya::{Check, path};
use rustc_hir::{def::DefKind, def_id::DefId};
use rustc_middle::ty::TyCtxt;
use serde_json::Value;

fn local(tcx: TyCtxt<'_>, kind: DefKind, key: &str) -> Check<DefId> {
    tcx.iter_local_def_id()
        .map(|id| id.to_def_id())
        .find(|&id| tcx.def_kind(id) == kind && path(tcx, id) == key)
        .ok_or_else(|| format!("missing {key}"))
}

impl Workspace for Project {
    fn inspect(&self, tcx: TyCtxt<'_>, adapter: &str, report: &mut Value) -> Check<()> {
        match adapter {
            "contracts" => {
                report["bindings"] = selection::inspect(tcx)?;
                report["models"] = registry::models(tcx)?;
            }
            "borrowing" => report["borrow"] = borrow::inspect(tcx)?,
            name @ ("expressions" | "substitution") => {
                report["program"] = trees::lower(tcx, name == "substitution")?;
            }
            _ => {}
        }
        Ok(())
    }

    fn select(&self, root: &Path, metadata: &Value, target: &Value) -> Option<String> {
        if !root.join("validation/driver/Cargo.toml").is_file() {
            return None;
        }
        let value = match target["kind"][0].as_str()? {
            "lib" => &metadata["lib"],
            "bin" => &metadata["bin"][target["name"].as_str()?],
            _ => return None,
        };
        value.as_str().map(str::to_owned)
    }

    fn compare(&self, session: &Session, report: &Value) -> Check<bool> {
        check::check_target(session, report)
    }

    fn extract(&self, session: &Session) -> Check<()> {
        check::extract(session)
    }

    fn verify(&self, session: &Session, args: &[String]) -> Check<()> {
        if !session.joint() || args.len() > 1 {
            return Err("expected a workspace verification group".into());
        }
        let status = nightly("bash")
            .current_dir(&session.root)
            .arg("scripts/verify.sh")
            .args(args)
            .status()
            .map_err(|e| e.to_string())?;
        if !status.success() {
            return Err("acceptance suite failed".into());
        }
        Ok(())
    }

    fn help(&self) -> &'static str {
        "  extract    Compare current compiler inputs with the validation models\n  verify     Run repository verification groups\n"
    }
}

fn main() -> ExitCode {
    cargo_alaya::run(Some(&Project))
}
