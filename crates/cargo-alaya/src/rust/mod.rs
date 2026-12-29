//! Rust execution language and compiler facts. Proof terms are opaque here.
pub(crate) mod borrowck;
pub(crate) mod layout;
mod mir;

pub(crate) use mir::{Address, Marker};

pub(crate) fn label(tcx: rustc_middle::ty::TyCtxt<'_>, id: rustc_hir::def_id::DefId) -> String {
    if tcx.def_kind(id) == rustc_hir::def::DefKind::AssocFn {
        let path = tcx.def_path_str(id);
        return if id.is_local() {
            format!("{}::{path}", tcx.crate_name(id.krate))
        } else {
            path
        };
    }
    crate::path(tcx, id)
}
