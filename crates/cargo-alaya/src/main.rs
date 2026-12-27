//! Cargo subcommand and rustc workspace wrapper. Only the selected rustc
//! invocation writes a report. Other workspace crates use Cargo normally.
#![feature(rustc_private)]
#![forbid(unsafe_code)]

extern crate rustc_ast;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;

mod command;
mod definitions;
mod programs;
mod verify;

use rustc_ast::LitKind;
use rustc_driver::{Callbacks, Compilation};
use rustc_hir::{ExprKind, def::DefKind, def_id::DefId};
use rustc_interface::interface::Compiler;
use rustc_middle::ty::{self, TyCtxt};
use serde_json::{Value, json};
use std::{
    env, fs,
    path::PathBuf,
    process::{Command, ExitCode},
};

type Check<T> = Result<T, String>;

fn path(tcx: TyCtxt<'_>, id: DefId) -> String {
    let mut text = tcx.crate_name(id.krate).to_string();
    for component in &tcx.def_path(id).data {
        if let Some(name) = component.data.get_opt_name() {
            text.push_str("::");
            text.push_str(name.as_str());
        }
    }
    text
}

/// Read the typed constructors expanded by the module and math attributes.
/// HIR includes external modules, cfg selection and include! expansions.
fn sources(tcx: TyCtxt<'_>) -> Check<(Vec<Value>, Vec<Value>)> {
    let mut books = Vec::new();
    let mut math = Vec::new();
    let mut factories = std::collections::HashSet::new();
    let mut imported = Vec::new();
    for id in tcx.iter_local_def_id() {
        if tcx.def_kind(id) != DefKind::Const {
            continue;
        }
        let key = tcx.item_name(id.to_def_id());
        let (ty_name, items) = match key.as_str() {
            "BOOK" => ("alaya_core::language::Source", &mut books),
            "__ALAYA_MATH" => ("alaya_core::math::Source", &mut math),
            _ => continue,
        };
        let ty = tcx.type_of(id).instantiate_identity().skip_norm_wip();
        let ty::Adt(adt, _) = ty.kind() else { continue };
        if path(tcx, adt.did()) != ty_name {
            continue;
        }
        let body = tcx.hir_body_owned_by(id);
        let ExprKind::Struct(_, fields, _) = body.value.kind else {
            return Err("expected a literal Alaya source descriptor".into());
        };
        let owner = if key.as_str() == "__ALAYA_MATH" {
            let parent = tcx.parent(id.to_def_id());
            factories.insert(parent);
            parent
        } else {
            id.to_def_id()
        };
        let mut descriptor = json!({"item": path(tcx, owner)});
        for field in fields {
            if field.ident.name.as_str() == "definitions" {
                // Follow typed function references. An import alias, nested
                // module or cfg switch can change the actual definition.
                let ExprKind::AddrOf(_, _, array) = field.expr.kind else {
                    return Err("expected a definition slice".into());
                };
                let ExprKind::Array(entries) = array.kind else {
                    return Err("expected a literal definition list".into());
                };
                let mut references = Vec::new();
                for entry in entries {
                    let ExprKind::Path(ref p) = entry.kind else {
                        return Err("expected a function path in definitions".into());
                    };
                    let def = tcx
                        .typeck(id)
                        .qpath_res(p, entry.hir_id)
                        .opt_def_id()
                        .ok_or("unresolved mathematical definition")?;
                    imported.push(def);
                    references.push(path(tcx, def));
                }
                descriptor["definitions"] = json!(references);
                continue;
            }
            let ExprKind::Lit(lit) = field.expr.kind else {
                return Err("non-literal source field".into());
            };
            let LitKind::Str(text, _) = lit.node else {
                return Err("non-string source field".into());
            };
            descriptor[field.ident.name.as_str()] = Value::String(text.to_string());
        }
        items.push(descriptor);
    }
    // Matching a textual path alone would let a crate of the same name,
    // or an ordinary function returning a Definition, stand in for an item.
    for def in imported {
        if !factories.contains(&def) {
            return Err(format!(
                "expected a local #[logic] definition for {}",
                path(tcx, def)
            ));
        }
    }
    Ok((books, math))
}

struct Collect(PathBuf);
impl Callbacks for Collect {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let result = (|| -> Check<()> {
            let krate = tcx.crate_name(rustc_hir::def_id::LOCAL_CRATE).to_string();
            let (books, math) = sources(tcx)?;
            let mut report = json!({"crate":krate,"books":books,"math":math});
            programs::collect(tcx, &krate, &mut report)?;
            fs::write(
                &self.0,
                serde_json::to_vec_pretty(&report).map_err(|e| e.to_string())?,
            )
            .map_err(|e| e.to_string())
        })();
        if let Err(msg) = result {
            tcx.dcx().err(format!("Alaya: {msg}"));
            return Compilation::Stop;
        }
        Compilation::Continue
    }
}

fn dispatch() -> Check<ExitCode> {
    if let Some(out) = env::var_os("ALAYA_RUSTC_REPORT") {
        // Cargo's workspace wrapper receives the actual rustc path first.
        let args: Vec<_> = env::args().skip(1).collect();
        let report = PathBuf::from(out);
        let probe = format!(
            "--emit=metadata={}",
            report.with_extension("rmeta").display()
        );
        if !args.contains(&probe) {
            let status = Command::new(&args[0])
                .args(&args[1..])
                .status()
                .map_err(|e| e.to_string())?;
            return Ok(ExitCode::from(status.code().unwrap_or(1) as u8));
        }
        return Ok(rustc_driver::catch_with_exit_code(|| {
            rustc_driver::compiler_entrypoint(&args, &mut Collect(report))
        }));
    }
    let mut args = env::args().skip(1).collect::<Vec<_>>();
    if args.first().is_some_and(|a| a == "alaya") {
        args.remove(0);
    }
    command::run(args)?;
    Ok(ExitCode::SUCCESS)
}

fn main() -> ExitCode {
    match dispatch() {
        Ok(code) => code,
        Err(msg) => {
            eprintln!("cargo alaya: {msg}");
            ExitCode::FAILURE
        }
    }
}
