//! Compiler adapter for the supported Rust fragment. The Cargo frontend
//! selects targets and links reports without depending on rustc types.
#![feature(rustc_private)]
#![forbid(unsafe_code)]

extern crate rustc_abi;
extern crate rustc_ast;
extern crate rustc_borrowck;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_mir_dataflow;
extern crate rustc_span;

mod borrowck;
mod declarations;
mod extraction;
mod hir;
mod inline;
mod layout;
mod mir;
mod spec;
mod wrapper;

pub use declarations::{Dictionary, is_contract};
pub use hir::path;
use hir::{generated_by, identity};
pub use wrapper::{WRAPPER, marker, observation_path, wrapper, wrapper_with_observer};

pub type Check<T> = Result<T, String>;

pub(crate) fn label(tcx: rustc_middle::ty::TyCtxt<'_>, id: rustc_hir::def_id::DefId) -> String {
    if matches!(
        tcx.def_kind(id),
        rustc_hir::def::DefKind::AssocFn | rustc_hir::def::DefKind::Closure
    ) {
        let path = tcx.def_path_str(id);
        return if id.is_local() {
            format!("{}::{path}", tcx.crate_name(id.krate))
        } else {
            path
        };
    }
    crate::path(tcx, id)
}
