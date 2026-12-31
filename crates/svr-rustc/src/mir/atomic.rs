//! Only sequentially consistent integer primitives have rules in SVR.
//! Both the inherent implementation and the order are resolved by rustc.
use super::{AggregateKind, Callee, Check, Frame, MirOperand, R, S, T, Terminator, mir, ty};
use rustc_span::sym;
use svr_ir::cfg::Rmw;

impl<'tcx> Frame<'_, 'tcx> {
    /// Require the literal to be the final assignment before the call.
    /// An order chosen dynamically needs a different proof.
    fn seq_cst(&self, bb: mir::BasicBlock, arg: &MirOperand<'tcx>) -> bool {
        let MirOperand::Move(p) = arg else {
            return false;
        };
        let Some(stmt) = self.body.basic_blocks[bb].statements.last() else {
            return false;
        };
        let S::Assign(init) = &stmt.kind else {
            return false;
        };
        let R::Aggregate(kind, fields) = &init.1 else {
            return false;
        };
        let AggregateKind::Adt(id, index, ..) = &**kind else {
            return false;
        };
        init.0 == *p
            && p.projection.is_empty()
            && fields.is_empty()
            && self.tcx.is_diagnostic_item(sym::Ordering, *id)
            && self.tcx.adt_def(*id).variant(*index).name == sym::SeqCst
    }

    pub(super) fn atomic_call(
        &self,
        bb: mir::BasicBlock,
        t: &T<'tcx>,
    ) -> Check<Option<Terminator<Callee>>> {
        let T::Call {
            func,
            args,
            destination,
            target: Some(next),
            ..
        } = t
        else {
            return Ok(None);
        };
        let tcx = self.tcx;
        let Some((id, _)) = func.const_fn_def() else {
            return Ok(None);
        };
        let Some(imp) = tcx.inherent_impl_of_assoc(id) else {
            return Ok(None);
        };
        let Some(def) = tcx
            .type_of(imp)
            .instantiate_identity()
            .skip_norm_wip()
            .ty_adt_def()
        else {
            return Ok(None);
        };
        if !tcx.is_diagnostic_item(sym::Atomic, def.did()) || id.krate != def.did().krate {
            return Ok(None);
        }
        let [receiver, values @ .., order] = &args[..] else {
            return Err("unsupported atomic method".into());
        };
        if !self.seq_cst(bb, &order.node) {
            return Err("expected literal Ordering::SeqCst for an atomic operation".into());
        }
        let (MirOperand::Move(p) | MirOperand::Copy(p)) = &receiver.node else {
            return Err("expected atomic reference".into());
        };
        if !p.projection.is_empty()
            || !matches!(p.ty(self.body,tcx).ty.kind(), ty::Ref(_,inner,m)
            if !m.is_mut() && crate::layout::atomic(tcx, inner).is_some())
        {
            return Err("expected a shared reference to an atomic integer".into());
        }
        let h = p.local.index();
        let to = next.index();
        Ok(Some(match (tcx.item_name(id).as_str(), values) {
            ("load", []) => Terminator::AtomicLoad(h, self.place(*destination)?.0, to),
            ("store", [v]) => Terminator::AtomicStore(h, self.operand(&v.node)?, to),
            (name, [v]) => {
                let op = match name {
                    "swap" => Rmw::Swap,
                    "fetch_add" => Rmw::Add,
                    "fetch_sub" => Rmw::Sub,
                    _ => return Err(format!("unsupported atomic method {name}")),
                };
                Terminator::AtomicRmw(
                    op,
                    h,
                    self.operand(&v.node)?,
                    self.place(*destination)?.0,
                    to,
                )
            }
            (method, _) => return Err(format!("unsupported atomic method {method}")),
        }))
    }
}
