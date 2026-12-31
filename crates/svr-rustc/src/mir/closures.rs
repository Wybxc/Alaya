//! Closure code is a separate MIR body. Recover the real receiver and
//! untuple the RustCall arguments, then use the ordinary call protocol.
use super::{
    Argument, Callee, Check, DefId, Destination, Frame, LoanArgument, MirOperand, Operand, Shape,
    T, Terminator, identity, ty,
};
use rustc_span::sym;

impl<'tcx> Frame<'_, 'tcx> {
    pub(super) fn closure_call(
        &self,
        terminator: &T<'tcx>,
        calls: &mut Vec<DefId>,
    ) -> Check<Option<Terminator<Callee>>> {
        let T::Call {
            func,
            args,
            destination,
            target: Some(next),
            ..
        } = terminator
        else {
            return Ok(None);
        };
        let Some((method, types)) = func.const_fn_def() else {
            return Ok(None);
        };
        if self.tcx.def_kind(method) != rustc_hir::def::DefKind::AssocFn {
            return Ok(None);
        }
        let trait_id = self.tcx.parent(method);
        let items = self.tcx.lang_items();
        let mutable =
            Some(trait_id) == items.fn_mut_trait() && self.tcx.item_name(method) == sym::call_mut;
        let shared = Some(trait_id) == items.fn_trait() && self.tcx.item_name(method) == sym::call;
        let once =
            Some(trait_id) == items.fn_once_trait() && self.tcx.item_name(method) == sym::call_once;
        if !(mutable || shared || once) {
            return Ok(None);
        }
        let receiver = types.type_at(0);
        let [env, packed] = &args[..] else {
            return Err("invalid RustCall arity".into());
        };
        let (MirOperand::Move(p) | MirOperand::Copy(p)) = env.node else {
            return Err("expected a closure receiver".into());
        };
        let callee = match receiver.kind() {
            ty::Closure(id, _) if matches!(self.shapes[p.local.index()], Shape::Struct(key,_) if key == id) =>
            {
                calls.push(id);
                Callee::Direct(identity(self.tcx, id))
            }
            ty::Param(param)
                if mutable
                    && crate::spec::contract::receiver(self.body.local_decls[p.local].ty)
                        == Some(param.index) =>
            {
                let operation = self
                    .environments
                    .get(&param.index)
                    .ok_or("FnMut receiver needs an operation signature")?;
                Callee::Formal {
                    parameter: operation.parameter,
                }
            }
            _ => return Err("unknown closure receiver".into()),
        };
        if !p.projection.is_empty()
            || self.reference(p.local) == once
            || self.shared(p.local) != shared
            || (mutable && matches!(env.node, MirOperand::Copy(_)))
        {
            return Err("closure receiver type or access does not match the call".into());
        }
        let receiver = if once {
            Argument::Value(self.operand(&env.node)?)
        } else if shared {
            Argument::Loan(LoanArgument::Shared(p.local.index()))
        } else {
            Argument::Loan(LoanArgument::Mutable(p.local.index()))
        };
        let mut inputs = vec![receiver];
        match packed.node {
            MirOperand::Move(t) | MirOperand::Copy(t) => {
                let (place, Shape::Tuple(fields)) = self.place(t)? else {
                    return Err("expected a tuple of RustCall arguments".into());
                };
                for i in 0..fields.len() {
                    let field = place.field(i);
                    let operand = if matches!(packed.node, MirOperand::Move(_)) {
                        Operand::Move(field)
                    } else {
                        Operand::Read(field)
                    };
                    inputs.push(Argument::Value(operand));
                }
            }
            _ if packed.node.ty(self.body, self.tcx).is_unit() => {}
            _ => return Err("unsupported RustCall argument".into()),
        }
        let dst = Destination::Place(self.place(*destination)?.0);
        Ok(Some(Terminator::Call(callee, inputs, dst, next.index())))
    }
}
