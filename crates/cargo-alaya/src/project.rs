//! An optional, statically linked extension for workspace-specific reports.
//! This API cannot mark a program verified or change its checked inputs.
pub use crate::declarations::{Dictionary, is_contract};
use crate::{Check, session::Session};
use rustc_middle::ty::TyCtxt;
use serde_json::Value;
use std::path::Path;

pub trait Workspace: Sync {
    fn select(&self, root: &Path, metadata: &Value, target: &Value) -> Option<String>;
    fn inspect(&self, tcx: TyCtxt<'_>, key: &str, report: &mut Value) -> Check<()>;
    fn compare(&self, session: &Session, report: &Value) -> Check<bool>;
    fn extract(&self, session: &Session) -> Check<()>;
    fn verify(&self, session: &Session, args: &[String]) -> Check<()>;
    fn help(&self) -> &'static str;
}
