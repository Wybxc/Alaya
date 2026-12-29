use crate::{
    permissions::Root,
    types::{Expr, Range},
};
use alaya_ir::program::Law;
use serde::{Deserialize, Serialize};

/// Owner, theorem, integer arguments and an optional associated signature.
/// Extraction records the selected implementation. Only a resolved law
/// can appear in a verification program.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Application<A = Law>(pub String, pub String, pub Vec<Expr>, pub Option<A>);

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Signature {
    pub inputs: Vec<Range>,
    pub outputs: Vec<Range>,
    pub roots: Vec<Root>,
    pub returns_ref: bool,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
}

/// Visit only proposition positions. A ghost definition and the
/// executable body never contribute names to this resolution pass.
pub fn references<'a>(clauses: impl Iterator<Item = &'a mut Expr>) -> Vec<&'a mut Expr> {
    let mut pending: Vec<_> = clauses.collect();
    let mut references = Vec::new();
    while let Some(expr) = pending.pop() {
        match expr {
            Expr::Logic(..) => references.push(expr),
            Expr::Not(a) => pending.push(a),
            Expr::And(a, b) | Expr::Or(a, b) | Expr::Iff(a, b) => {
                pending.push(a);
                pending.push(b);
            }
            _ => {}
        }
    }
    references
}
