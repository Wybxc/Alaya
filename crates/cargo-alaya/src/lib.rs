//! Cargo subcommand and rustc workspace wrapper. Only the selected rustc
//! invocations write reports. Cargo manages workspace and dependency builds.
#![feature(rustc_private)]
#![forbid(unsafe_code)]

extern crate rustc_ast;
extern crate rustc_borrowck;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_mir_dataflow;
extern crate rustc_span;

mod archive;
mod command;
mod declarations;
mod definitions;
mod diagnostics;
mod library;
mod link;
pub mod project;
mod rust;
pub mod session;
mod spec;
mod targets;
mod verification;
mod verify;

use rustc_ast::LitKind;
use rustc_hir::{ExprKind, def::DefKind, def_id::DefId};
use rustc_middle::ty::{self, TyCtxt};
use serde_json::{Value, json};
use std::{env, process::ExitCode};
pub type Check<T> = Result<T, String>;

pub fn path(tcx: TyCtxt<'_>, id: DefId) -> String {
    let mut text = tcx.crate_name(id.krate).to_string();
    for component in &tcx.def_path(id).data {
        if let Some(name) = component.data.get_opt_name() {
            text.push_str("::");
            text.push_str(name.as_str());
        }
    }
    text
}

/// Generated descriptors and proof markers are recognized by the expanding
/// macro as well as their typed shape. User-defined names remain ordinary Rust.
fn generated_by(tcx: TyCtxt<'_>, id: rustc_hir::def_id::LocalDefId, names: &[&str]) -> bool {
    let generated = |span: rustc_span::Span| {
        span.ctxt().outer_expn_data().macro_def_id.is_some_and(|m| {
            tcx.crate_name(m.krate).as_str() == "alaya_macros"
                && names.contains(&tcx.item_name(m).as_str())
        })
    };
    generated(tcx.def_span(id)) || tcx.def_ident_span(id).is_some_and(generated)
}

/// A DefId is local to one compiler invocation. The DefPathHash contains
/// both the disambiguated crate and item identities. Only compare hashes
/// produced by this Cargo check, never across stored artifacts.
fn identity(tcx: TyCtxt<'_>, id: DefId) -> String {
    let key = tcx.def_path_hash(id);
    format!(
        "{:016x}{:016x}",
        key.stable_crate_id().as_u64(),
        key.local_hash().as_u64()
    )
}

/// Read the typed constructors expanded by the module and math attributes.
/// HIR includes external modules, cfg selection and include! expansions.
fn sources(tcx: TyCtxt<'_>, report: &mut Value) -> Check<()> {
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
            "BOOK" => ("alaya_elab::language::Source", &mut books),
            "__ALAYA_MATH" if generated_by(tcx, id, &["logic", "goal"]) => {
                ("alaya_elab::math::Source", &mut math)
            }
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
    declarations::laws(tcx, &mut books)?;
    if !factories.is_empty() {
        report["math_ids"] = Value::Object(
            factories
                .into_iter()
                .map(|id| (identity(tcx, id), json!(path(tcx, id))))
                .collect(),
        );
    }
    report["books"] = Value::Array(books);
    report["math"] = Value::Array(math);
    Ok(())
}

fn dispatch(project: Option<&'static dyn project::Workspace>) -> Check<ExitCode> {
    if let Some(status) = targets::wrapper(project) {
        return status;
    }
    let mut args = env::args().skip(1).collect::<Vec<_>>();
    if args.first().is_some_and(|a| a == "alaya") {
        args.remove(0);
    }
    command::run(args, project)?;
    Ok(ExitCode::SUCCESS)
}

/// Run the same rustc wrapper and verification pipeline in a standard CLI
/// or in a workspace which supplies additional correspondence checks.
pub fn run(project: Option<&'static dyn project::Workspace>) -> ExitCode {
    match dispatch(project) {
        Ok(code) => code,
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::from(101)
        }
    }
}
