//! Preserve rustc's cleanup edges at explicitly unwind-aware unit functions.
//! A checked callee can also have a normal-only signature. Lean selects the
//! delivery rule from that signature, without trusting a caller-side guess.
use super::{
    Callee, Check, Constant, Destination, Expansion, Frame, Operand, RegisterResult, T, Terminator,
    address, mir, rust_type_in,
};

impl Expansion<'_> {
    fn cleanup(&mut self, action: mir::UnwindAction) -> usize {
        match action {
            mir::UnwindAction::Cleanup(block) => block.index(),
            mir::UnwindAction::Continue => self.append(Vec::new(), Terminator::Resume),
            mir::UnwindAction::Terminate(_) | mir::UnwindAction::Unreachable => {
                self.append(Vec::new(), Terminator::Unreachable)
            }
        }
    }
}

impl<'tcx> Frame<'_, 'tcx> {
    pub(super) fn unwinding(
        &self,
        t: &T<'tcx>,
        term: Terminator<Callee>,
        extra: &mut Expansion<'_>,
    ) -> Check<Terminator<Callee>> {
        let T::Call {
            func,
            destination,
            target,
            unwind,
            ..
        } = t
        else {
            return Ok(if matches!(t, T::UnwindResume) {
                Terminator::Resume
            } else {
                term
            });
        };
        if target.is_none()
            && let Some((id, _)) = func.const_fn_def()
            && Some(id) == self.tcx.lang_items().panic_fn()
        {
            return Ok(Terminator::Goto(extra.cleanup(*unwind)));
        }
        if !destination.ty(self.body, self.tcx).ty.is_unit() {
            return Ok(term);
        }
        let Terminator::Call(callee, args, Destination::Place(dest), normal) = term else {
            return Ok(term);
        };
        let flag = extra.scratch(rust_type_in(self.tcx, self.env, self.tcx.types.bool)?);
        let cleanup = extra.cleanup(*unwind);
        let dispatch = extra.append(
            Vec::new(),
            Terminator::Switch(
                Operand::Read(address(flag, false)),
                vec![(Constant::Int("0".into()), normal)],
                cleanup,
            ),
        );
        let outcome = RegisterResult::Outcome(dest, flag, dispatch, cleanup);
        Ok(Terminator::Call(
            callee,
            args,
            Destination::Register(outcome),
            normal,
        ))
    }
}
