//! A scalar predicate that reads a dynamic array element is a finite
//! choice over the corresponding slots. Check bounds on each path that
//! actually evaluates the read, including under negation and short-circuiting.
use super::{
    B, Check, Clause, Clauses, E, Expr, Logical, Res, Scalar, Shape, bin, both, select_result,
    shape_of,
};
use rustc_hir::{
    UnOp,
    intravisit::{self, Visitor},
};

#[derive(Default)]
struct Reads<'tcx>(Vec<(&'tcx Expr<'tcx>, &'tcx Expr<'tcx>)>);

impl<'tcx> Visitor<'tcx> for Reads<'tcx> {
    fn visit_expr(&mut self, e: &'tcx Expr<'tcx>) {
        if let E::Index(base, index, _) = e.kind
            && !matches!(index.kind, E::Lit(_))
        {
            self.0.push((base, index));
        }
        intravisit::walk_expr(self, e);
    }
}

struct Guarded {
    reads: Option<Clause>,
    value: Clause,
}

impl<'tcx> Clauses<'tcx> {
    pub(super) fn checked(&self, e: &'tcx Expr<'tcx>) -> Check<Clause> {
        let g = self.guarded(e)?;
        Ok(if let Some(bound) = g.reads {
            both(bound, g.value)
        } else {
            g.value
        })
    }

    fn guarded(&self, e: &'tcx Expr<'tcx>) -> Check<Guarded> {
        let mut reads = Reads::default();
        reads.visit_expr(e);
        if reads.0.is_empty() {
            return Ok(Guarded {
                reads: None,
                value: self.clause(e)?,
            });
        }
        if let E::Binary(op, lhs, rhs) = e.kind
            && matches!(op.node, B::And | B::Or)
        {
            let a = self.guarded(lhs)?;
            let b = self.guarded(rhs)?;
            let and = op.node == B::And;
            let right = b.reads.map(|guard| {
                let skip = if and {
                    Clause::Logical(Logical::Not(Box::new(a.value.clone())))
                } else {
                    a.value.clone()
                };
                Clause::Logical(bin(Logical::Or, skip, guard))
            });
            return Ok(Guarded {
                reads: super::exit::combine(a.reads, right),
                value: Clause::Logical(bin(
                    if and { Logical::And } else { Logical::Or },
                    a.value,
                    b.value,
                )),
            });
        }
        if let E::Unary(UnOp::Not, arg) = e.kind
            && self.types.expr_ty(arg).is_bool()
        {
            let g = self.guarded(arg)?;
            return Ok(Guarded {
                reads: g.reads,
                value: Clause::Logical(Logical::Not(Box::new(g.value))),
            });
        }

        let mut selected = None;
        let mut len = usize::MAX;
        for (base, index) in reads.0 {
            let Shape::Array(fields) = shape_of(self.tcx, self.types.expr_ty(base))? else {
                return Err("expected a fixed array in an indexed clause".into());
            };
            let E::Path(ref q) = index.kind else {
                return Err("expected a usize input parameter as array index".into());
            };
            let Res::Local(id) = self.types.qpath_res(q, index.hir_id) else {
                return Err("expected a local index".into());
            };
            let &(slot, _) = self.bindings.get(&id).ok_or("unbound array index")?;
            if self.result == Some(id) || self.types.expr_ty(index) != self.tcx.types.usize {
                return Err("expected a usize input parameter as array index".into());
            }
            if selected
                .replace(slot)
                .is_some_and(|previous| previous != slot)
            {
                return Err("use separate predicates for independent array indexes".into());
            }
            len = len.min(fields.len());
        }
        let slot = selected.unwrap();
        let mut context = self.clone();
        let mut arms = Vec::new();
        for i in 0..len {
            context.index = Some(i);
            arms.push(vec![context.clause(e)?]);
        }
        if len == 0 {
            return Err("cannot index an empty array in a contract".into());
        }
        let bound = Clause::Scalar(bin(
            Scalar::Lt,
            Scalar::Slot(slot),
            Scalar::Int(len.to_string()),
        ));
        Ok(Guarded {
            reads: Some(bound),
            value: select_result(slot, arms)?.remove(0),
        })
    }
}
