//! The data pointer stays in the call frame. Only the length of a
//! borrowck MIR fake pointer is observable. No raw access is introduced.
use super::{
    Check, Frame, MirOperand, Operand, Place, ProjectionElem, R, Statement, UnOp, address, mir, ty,
};

pub(super) fn parameter(t: ty::Ty<'_>) -> bool {
    matches!(t.kind(), ty::Ref(_, inner, m) if m.is_mut() && matches!(inner.kind(), ty::Slice(_)))
}

pub(super) fn metadata_slot(t: ty::Ty<'_>) -> bool {
    matches!(t.kind(), ty::RawPtr(inner, m) if !m.is_mut() && matches!(inner.kind(), ty::Slice(_)))
}

impl<'tcx> Frame<'_, 'tcx> {
    pub(super) fn slice(&self, l: mir::Local) -> bool {
        parameter(self.body.local_decls[l].ty)
    }

    fn indexed(&self, p: Place<'tcx>) -> Option<(usize, Operand)> {
        let [ProjectionElem::Deref, ProjectionElem::Index(index)] = p.projection[..] else {
            return None;
        };
        self.slice(p.local).then(|| {
            (
                p.local.index(),
                Operand::Read(address(index.index(), false)),
            )
        })
    }

    pub(super) fn slice_assignment(
        &self,
        dst: Place<'tcx>,
        r: &R<'tcx>,
    ) -> Check<Option<Statement>> {
        let local = |p: Place<'tcx>| {
            p.projection.is_empty()
                && p.local.index() > self.body.arg_count
                && metadata_slot(self.body.local_decls[p.local].ty)
        };
        let stmt = match r {
            R::RawPtr(mir::RawPtrKind::FakeForPtrMetadata, src)
                if local(dst)
                    && self.slice(src.local)
                    && matches!(src.projection[..], [ProjectionElem::Deref]) =>
            {
                Statement::SliceLen(address(dst.local.index(), false), src.local.index())
            }
            R::UnaryOp(UnOp::PtrMetadata, MirOperand::Copy(src) | MirOperand::Move(src))
                if local(*src) =>
            {
                Statement::Assign(
                    self.place(dst)?.0,
                    vec![Operand::Read(address(src.local.index(), false))],
                )
            }
            R::Use(value, _) if let Some((h, i)) = self.indexed(dst) => {
                Statement::StoreIndex(h, i, self.operand(value)?)
            }
            R::Use(MirOperand::Move(src) | MirOperand::Copy(src), _)
                if let Some((h, i)) = self.indexed(*src) =>
            {
                Statement::LoadIndex(self.place(dst)?.0, h, i)
            }
            _ => return Ok(None),
        };
        Ok(Some(stmt))
    }
}
