//! Keep a raw address distinct from a register backed by a Rust reborrow.
//! A nonescaping wrapping offset is represented by a (base, index)
//! temporary. The wrapping operation has no safety premise. At its use
//! the checked projection must designate a real cell in the original
//! allocation, without overflow. A computed address cannot escape this
//! representation or be passed as a numerical argument.
use super::{
    Callee, Check, Expansion, Frame, MirOperand, Operand, Place, ProjectionElem, R, S, Statement,
    T, Terminator, TyCtxt, address, mir, number, ty,
};
use rustc_hir::def::DefKind;
use rustc_span::sym;
use std::collections::HashSet;
use svr_ir::cfg::IndexBase;

#[derive(Default)]
pub(super) struct Pointers {
    pub loans: HashSet<mir::Local>,
    offsets: HashSet<mir::Local>,
}

#[derive(PartialEq, Eq)]
enum Method {
    Cast,
    IsNull,
    Offset,
    Read,
    Write,
}

fn method<'tcx>(tcx: TyCtxt<'tcx>, f: &MirOperand<'tcx>) -> Option<Method> {
    let (id, _) = f.const_fn_def()?;
    if tcx.def_kind(id) != DefKind::AssocFn {
        return None;
    }
    let imp = tcx.parent(id);
    if !matches!(tcx.def_kind(imp), DefKind::Impl { of_trait: false })
        || !tcx
            .type_of(imp)
            .instantiate_identity()
            .skip_norm_wip()
            .is_raw_ptr()
    {
        return None;
    }
    Some(match tcx.item_name(id).as_str() {
        "is_null" => Method::IsNull,
        "cast" => Method::Cast,
        "wrapping_add" => Method::Offset,
        "read" => Method::Read,
        "write" => Method::Write,
        _ => return None,
    })
}

impl Pointers {
    pub fn collect<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>) -> Check<Self> {
        let mut p = Self::default();
        for block in body.basic_blocks.iter() {
            for s in &block.statements {
                if let S::Assign(a) = &s.kind
                    && let R::RawPtr(mir::RawPtrKind::Mut, _) = a.1
                {
                    p.loans.insert(a.0.local);
                }
            }
            if let T::Call {
                func, destination, ..
            } = &block.terminator.kind
                && method(tcx, func) == Some(Method::Offset)
            {
                if !destination.projection.is_empty() || destination.local.index() <= body.arg_count
                {
                    return Err("computed pointer must remain a local offset".into());
                }
                p.offsets.insert(destination.local);
            }
        }
        // rustc copies a named pointer into separate receiver temporaries.
        // Propagate the representation through every local copy, including
        // block parameters whose definitions follow a back-edge.
        loop {
            let mut changed = false;
            for s in body.basic_blocks.iter().flat_map(|b| &b.statements) {
                if let S::Assign(a) = &s.kind
                    && let R::Use(MirOperand::Copy(src) | MirOperand::Move(src), _) = a.1
                    && src.projection.is_empty()
                    && p.offsets.contains(&src.local)
                {
                    if !a.0.projection.is_empty() || a.0.local.index() <= body.arg_count {
                        return Err("computed pointer must remain a local offset".into());
                    }
                    changed |= p.offsets.insert(a.0.local);
                }
            }
            if !changed {
                break;
            }
        }
        if !p.loans.is_disjoint(&p.offsets) {
            return Err("a loan register cannot also hold an offset".into());
        }
        Ok(p)
    }

    pub fn view<'tcx>(&self, tcx: TyCtxt<'tcx>, l: mir::Local, t: ty::Ty<'tcx>) -> ty::Ty<'tcx> {
        if self.offsets.contains(&l) {
            ty::Ty::new_tup(tcx, &[t, tcx.types.usize])
        } else {
            t
        }
    }

    pub fn check_place(&self, l: mir::Local) -> Check<()> {
        if self.loans.contains(&l) {
            return Err("raw access requires recovering an exclusive loan".into());
        }
        if self.offsets.contains(&l) {
            return Err("a computed pointer may only be dereferenced".into());
        }
        Ok(())
    }
}

impl<'tcx> Frame<'_, 'tcx> {
    pub(super) fn buffer(&self, p: Place<'tcx>) -> Check<(IndexBase, Operand)> {
        if p.projection.is_empty() && self.pointers.offsets.contains(&p.local) {
            let base = address(p.local.index(), false);
            return Ok((
                IndexBase::Buffer(base.field(0)),
                Operand::Read(base.field(1)),
            ));
        }
        Ok((IndexBase::Buffer(self.place(p)?.0), number(0)))
    }

    fn indirect(&self, p: Place<'tcx>) -> bool {
        matches!(p.projection[..], [ProjectionElem::Deref])
            && self.body.local_decls[p.local].ty.is_raw_ptr()
            && !self.pointers.loans.contains(&p.local)
    }

    pub(super) fn buffer_assignment(
        &self,
        dst: Place<'tcx>,
        rhs: &R<'tcx>,
    ) -> Check<Option<Statement>> {
        if let R::Cast(
            mir::CastKind::PointerCoercion(ty::adjustment::PointerCoercion::MutToConstPointer, _),
            value,
            _,
        ) = rhs
        {
            let source = value.place().ok_or("expected a raw pointer source")?;
            return Ok(Some(Statement::CastPointer(
                self.place(dst)?.0,
                self.place(source)?.0,
            )));
        }
        let R::Use(value, _) = rhs else {
            return Ok(None);
        };
        if dst.projection.is_empty() && self.pointers.offsets.contains(&dst.local) {
            let components = match value {
                MirOperand::Copy(p) | MirOperand::Move(p)
                    if p.projection.is_empty() && self.pointers.offsets.contains(&p.local) =>
                {
                    let base = address(p.local.index(), false);
                    vec![if matches!(value, MirOperand::Move(_)) {
                        Operand::Move(base)
                    } else {
                        Operand::Read(base)
                    }]
                }
                _ => vec![self.operand(value)?, number(0)],
            };
            return Ok(Some(Statement::Assign(
                address(dst.local.index(), false),
                components,
            )));
        }
        if self.indirect(dst) {
            let (base, index) = self.buffer(Place::from(dst.local))?;
            return Ok(Some(Statement::StoreIndex(
                base,
                index,
                self.operand(value)?,
            )));
        }
        if let MirOperand::Copy(p) | MirOperand::Move(p) = value
            && self.indirect(*p)
        {
            let (base, index) = self.buffer(Place::from(p.local))?;
            return Ok(Some(Statement::LoadIndex(self.place(dst)?.0, base, index)));
        }
        Ok(None)
    }

    pub(super) fn buffer_call(
        &self,
        t: &T<'tcx>,
        extra: &mut Expansion<'_>,
    ) -> Check<Option<Terminator<Callee>>> {
        let T::Call {
            func,
            args,
            destination,
            target: Some(target),
            ..
        } = t
        else {
            return Ok(None);
        };
        if let Some((id, _)) = func.const_fn_def()
            && (self
                .tcx
                .is_diagnostic_item(sym::ptr_copy_nonoverlapping, id)
                || self.tcx.intrinsic(id).is_some_and(|intrinsic| {
                    intrinsic.name == ty::Intrinsic::Rustc(sym::copy_nonoverlapping)
                }))
        {
            let [src, dst, count] = &args[..] else {
                return Err("invalid non-overlapping copy signature".into());
            };
            let from = src.node.place().ok_or("expected a raw copy source")?;
            let to = dst.node.place().ok_or("expected a raw copy destination")?;
            return Ok(Some(Terminator::CopyArray(
                self.place(from)?.0,
                self.place(to)?.0,
                self.operand(&count.node)?,
                target.index(),
            )));
        }
        let Some(op) = method(self.tcx, func) else {
            return Ok(None);
        };
        let [arg, tail @ ..] = &args[..] else {
            return Err("missing pointer receiver".into());
        };
        let stmt = match (op, tail) {
            (Method::IsNull, []) => {
                let source = arg.node.place().ok_or("null test requires an address")?;
                Statement::IsNull(self.place(*destination)?.0, self.place(source)?.0)
            }
            (Method::Cast, []) => {
                let source = arg.node.place().ok_or("pointer cast requires an address")?;
                Statement::CastPointer(self.place(*destination)?.0, self.place(source)?.0)
            }
            (Method::Offset, [steps]) => Statement::Assign(
                address(destination.local.index(), false),
                vec![self.operand(&arg.node)?, self.operand(&steps.node)?],
            ),
            (method, _) => {
                let p = arg.node.place().ok_or("expected a pointer receiver")?;
                let (base, index) = self.buffer(p)?;
                match (method, tail) {
                    (Method::Read, []) => {
                        Statement::LoadIndex(self.place(*destination)?.0, base, index)
                    }
                    (Method::Write, [value]) => {
                        Statement::StoreIndex(base, index, self.operand(&value.node)?)
                    }
                    _ => return Err("invalid raw pointer arguments".into()),
                }
            }
        };
        let next = extra.append(vec![stmt], Terminator::Goto(target.index()));
        Ok(Some(Terminator::Goto(next)))
    }
}
