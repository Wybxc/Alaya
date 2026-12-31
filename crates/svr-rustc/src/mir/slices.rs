//! The data pointer stays in the call frame. Only the length of a
//! borrowck MIR fake pointer is observable. No raw access is introduced.
use super::{
    Callee, Check, Expansion, Frame, MirOperand, Operand, Place, ProjectionElem, R, Statement, T,
    Terminator, TyCtxt, UnOp, address, bin, mir, number, rust_type_in, ty,
};
use rustc_middle::mir::visit::{VisitPlacesWith, Visitor};
use std::collections::BTreeMap;

fn length_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: &T<'tcx>,
) -> Option<(Place<'tcx>, Place<'tcx>, mir::BasicBlock, bool)> {
    if let T::Call {
        func,
        args,
        destination,
        target: Some(next),
        ..
    } = t
        && let Some((id, _)) = func.const_fn_def()
        && let Some(empty) = crate::layout::length_query(tcx, id)
        && let [arg] = &args[..]
        && let MirOperand::Move(p) | MirOperand::Copy(p) = arg.node
        && p.projection.is_empty()
    {
        Some((p, *destination, *next, empty))
    } else {
        None
    }
}

/// Only the temporary in `len(&*xs)` is treated as a private reborrow.
/// The loan has the original issuance and death points. Checking it
/// exclusively is conservative because Len only reads the descriptor
/// and the shared temporary has exactly one use.
pub(super) enum Receiver<'tcx> {
    Slice(ty::Ty<'tcx>),
    Array(u64),
}

pub(super) type Lengths<'tcx> = BTreeMap<mir::Local, Receiver<'tcx>>;

pub(super) fn lengths<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>) -> Check<Lengths<'tcx>> {
    let mut views = BTreeMap::new();
    for block in body.basic_blocks.iter() {
        let Some((receiver, _, _, _)) = length_call(tcx, &block.terminator.kind) else {
            continue;
        };
        // An array unsize may be followed by StorageDead for the
        // temporary reference. Preserve that event in executable MIR.
        let last = block.statements.iter().rev().find(|s| {
            !matches!(
                s.kind,
                mir::StatementKind::StorageDead(_) | mir::StatementKind::Nop
            )
        });
        let Some(mir::StatementKind::Assign(pair)) = last.map(|s| &s.kind) else {
            continue;
        };
        let (dst, rhs) = &**pair;
        if *dst != receiver || receiver.local.index() <= body.arg_count {
            continue;
        }
        match rhs {
            R::Ref(_, mir::BorrowKind::Shared, src)
                if matches!(src.projection[..], [ProjectionElem::Deref])
                    && parameter(body.local_decls[src.local].ty) =>
            {
                views.insert(
                    receiver.local,
                    Receiver::Slice(body.local_decls[src.local].ty),
                );
            }
            R::Cast(
                mir::CastKind::PointerCoercion(ty::adjustment::PointerCoercion::Unsize, _),
                op,
                _,
            ) if let ty::Ref(_, array, _) = op.ty(body, tcx).kind()
                && let ty::Array(_, n) = array.kind()
                && let Some(count) = n.try_to_target_usize(tcx) =>
            {
                views.insert(receiver.local, Receiver::Array(count));
            }
            _ => {}
        }
    }
    if !views.is_empty() {
        let mut counts = vec![0usize; body.local_decls.len()];
        VisitPlacesWith(|p: Place<'tcx>, c: mir::visit::PlaceContext| {
            if c.is_use() {
                counts[p.local.index()] += 1;
            }
        })
        .visit_body(body);
        if views.keys().any(|l| counts[l.index()] != 2) {
            return Err("a slice length receiver cannot escape its call".into());
        }
    }
    Ok(views)
}

pub(super) fn parameter(t: ty::Ty<'_>) -> bool {
    matches!(t.kind(), ty::Ref(_, inner, m) if m.is_mut() && matches!(inner.kind(), ty::Slice(_)))
}

pub(super) fn metadata_slot(t: ty::Ty<'_>) -> bool {
    matches!(t.kind(), ty::RawPtr(inner, m) if !m.is_mut() && matches!(inner.kind(), ty::Slice(_)))
}

impl<'tcx> Frame<'_, 'tcx> {
    pub(super) fn slice(&self, l: mir::Local) -> bool {
        parameter(self.body.local_decls[l].ty)
            || matches!(self.lengths.get(&l), Some(Receiver::Slice(_)))
    }

    pub(super) fn slice_len(
        &self,
        t: &T<'tcx>,
        extra: &mut Expansion<'_>,
    ) -> Check<Option<Terminator<Callee>>> {
        if let Some((p, destination, target, empty)) = length_call(self.tcx, t)
            && let Some(receiver) = self.lengths.get(&p.local)
        {
            let dest = self.place(destination)?.0;
            let mut code = Vec::new();
            match (receiver, empty) {
                (Receiver::Slice(_), false) => {
                    code.push(Statement::SliceLen(dest, p.local.index()))
                }
                (Receiver::Slice(_), true) => {
                    let tmp = address(
                        extra.scratch(rust_type_in(self.tcx, self.env, self.tcx.types.usize)?),
                        false,
                    );
                    code.push(Statement::SliceLen(tmp.clone(), p.local.index()));
                    code.push(Statement::Assign(
                        dest,
                        vec![bin(Operand::Eq, Operand::Read(tmp), number(0))],
                    ));
                }
                (Receiver::Array(_), _) => {
                    let n = Operand::Read(address(p.local.index(), false));
                    code.push(Statement::Assign(
                        dest,
                        vec![if empty {
                            bin(Operand::Eq, n, number(0))
                        } else {
                            n
                        }],
                    ));
                }
            }
            let next = extra.append(code, Terminator::Goto(target.index()));
            return Ok(Some(Terminator::Goto(next)));
        }
        Ok(None)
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
            // The actual borrow of the array remains in the MIR. Only
            // the one-use length receiver is reduced to its metadata.
            R::Cast(
                mir::CastKind::PointerCoercion(ty::adjustment::PointerCoercion::Unsize, _),
                _,
                _,
            ) if dst.projection.is_empty()
                && let Some(Receiver::Array(n)) = self.lengths.get(&dst.local) =>
            {
                Statement::Assign(address(dst.local.index(), false), vec![number(n)])
            }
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
                Statement::StoreIndex(svr_ir::cfg::IndexBase::Slice(h), i, self.operand(value)?)
            }
            R::Use(MirOperand::Move(src) | MirOperand::Copy(src), _)
                if let Some((h, i)) = self.indexed(*src) =>
            {
                Statement::LoadIndex(self.place(dst)?.0, svr_ir::cfg::IndexBase::Slice(h), i)
            }
            _ => return Ok(None),
        };
        Ok(Some(stmt))
    }
}
