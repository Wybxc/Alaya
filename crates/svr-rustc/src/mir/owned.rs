//! Owned pointer accesses. A loan immediately consumed by Option::take
//! conservatively reserves the entire box until the original MIR end point.
//! Load, overwrite, and conditional drop remain distinct checked steps.
//! Append expansion blocks so no original location is renumbered.
use super::{
    Address, Callee, Check, Expansion, Frame, Location, MirOperand, Place, ProjectionElem, R, S,
    Shape, Statement, T, Terminator, address, mir, number, rust_type_in, ty,
};
use rustc_hir::def::DefKind;
use std::collections::BTreeMap;
use svr_ir::types::{Field, RustType, TypeKind};

pub(super) struct Take {
    at: Location,
    owner: mir::Local,
    holder: mir::Local,
    field: Field,
}
pub(super) type Takes = BTreeMap<mir::BasicBlock, Take>;

impl<'tcx> Frame<'_, 'tcx> {
    pub(super) fn some_payload(&self, p: Place<'tcx>) -> bool {
        matches!(
            self.shapes[p.local.index()],
            Shape::Boxed { nullable: true, .. }
        ) && !self.reference(p.local)
            && matches!(p.projection[..], [ProjectionElem::Downcast(_,v),ProjectionElem::Field(f,_)] if v.index()==1 && f.index()==0)
    }

    fn member(&self, p: Place<'tcx>) -> Check<Option<Field>> {
        if matches!(p.projection[..], [ProjectionElem::Deref])
            && !self.reference(p.local)
            && let Shape::Boxed {
                nullable: false,
                payload: Some(ty),
                ..
            } = &self.shapes[p.local.index()]
        {
            return Ok(Some(Field {
                offset: 0,
                ty: ty.clone(),
            }));
        }
        let [ProjectionElem::Deref, ProjectionElem::Field(i, _)] = p.projection[..] else {
            return Ok(None);
        };
        let Shape::Boxed {
            nullable: false,
            fields,
            ..
        } = &self.shapes[p.local.index()]
        else {
            return Ok(None);
        };
        if self.reference(p.local) {
            return Ok(None);
        }
        fields
            .get(i.index())
            .cloned()
            .flatten()
            .map(Some)
            .ok_or_else(|| "a projected box field requires a known scalar layout and offset".into())
    }

    pub(super) fn register_takes(&mut self, locals: &mut [RustType]) -> Check<()> {
        for (bb, data) in self.body.basic_blocks.iter_enumerated() {
            let T::Call {
                func,
                args,
                target: Some(_),
                ..
            } = &data.terminator.kind
            else {
                continue;
            };
            let Some((def, _)) = func.const_fn_def() else {
                continue;
            };
            if self.tcx.def_kind(def) != DefKind::AssocFn
                || self.tcx.item_name(def).as_str() != "take"
            {
                continue;
            }
            let imp = self.tcx.parent(def);
            if !matches!(self.tcx.def_kind(imp), DefKind::Impl { of_trait: false }) {
                continue;
            }
            let impl_ty = self
                .tcx
                .try_normalize_erasing_regions(
                    ty::TypingEnv::fully_monomorphized(),
                    self.tcx.type_of(imp).instantiate_identity(),
                )
                .map_err(|_| "cannot resolve the Option method")?;
            let ty::Adt(adt, _) = impl_ty.kind() else {
                continue;
            };
            if Some(adt.did()) != self.tcx.lang_items().option_type() {
                continue;
            }
            let [arg] = &args[..] else { continue };
            let MirOperand::Move(p) = arg.node else {
                continue;
            };
            let Some(s) = data.statements.last() else {
                continue;
            };
            let S::Assign(pair) = &s.kind else { continue };
            let (dst, R::Ref(_, mir::BorrowKind::Mut { .. }, src)) = &**pair else {
                continue;
            };
            if p != *dst || !dst.projection.is_empty() || dst.local.index() <= self.body.arg_count {
                continue;
            }
            let Some(field) = self.member(*src)? else {
                continue;
            };
            if !matches!(field.ty.kind, TypeKind::Boxed(_, true, _)) {
                continue;
            }
            let at = Location {
                block: bb,
                statement_index: data.statements.len() - 1,
            };
            if !self.reservations.contains(&at) {
                return Err("missing loan at Option::take".into());
            }
            let holder = dst.local;
            let owner = src.local;
            let ty = rust_type_in(self.tcx, self.env, self.body.local_decls[owner].ty)?;
            let slot = &mut locals[holder.index() - 1 - self.body.arg_count];
            if !matches!(&slot.kind,TypeKind::Mutable(t) if **t==field.ty) {
                return Err("unexpected type for Option::take loan".into());
            }
            slot.kind = TypeKind::Mutable(Box::new(ty));
            self.takes.insert(
                bb,
                Take {
                    at,
                    owner,
                    holder,
                    field,
                },
            );
        }
        Ok(())
    }

    pub(super) fn owned_assignment(
        &self,
        loc: Location,
        dst: Place<'tcx>,
        rhs: &R<'tcx>,
    ) -> Check<Option<Statement>> {
        if let Some(t) = self.takes.get(&loc.block)
            && t.at == loc
        {
            return Ok(Some(Statement::Borrow(
                t.holder.index(),
                address(t.owner.index(), false),
            )));
        }
        if let R::Discriminant(p) = rhs
            && matches!(
                self.shapes[p.local.index()],
                Shape::Boxed { nullable: true, .. }
            )
        {
            return Ok(Some(Statement::IsSome(
                self.place(dst)?.0,
                self.place(*p)?.0,
            )));
        }
        if let R::Use(MirOperand::Copy(src) | MirOperand::Move(src), _) = rhs
            && let Some(field) = self.member(*src)?
        {
            return Ok(Some(Statement::ReadMember(
                self.place(dst)?.0,
                address(src.local.index(), false),
                field,
            )));
        }
        if let Some(field) = self.member(dst)? {
            let R::Use(op, _) = rhs else {
                return Err("expected a scalar operand for a box field".into());
            };
            return Ok(Some(Statement::StoreMember(
                address(dst.local.index(), false),
                field,
                self.operand(op)?,
            )));
        }
        Ok(None)
    }

    /// Keep each destructor as an ordinary verified function call. The
    /// explicit type arguments also select the implementation for a
    /// monomorphized field inside an otherwise unrelated record.
    fn destructor(&self, ty: ty::Ty<'tcx>, calls: &mut Vec<super::DefId>) -> Check<Option<Callee>> {
        if let ty::Adt(def, args) = ty.kind()
            && !def.is_box()
            && let Some(drop) = def.destructor(self.tcx)
        {
            let function = crate::identity(self.tcx, drop.did);
            let callee = if args.is_empty() {
                Callee::Direct(function)
            } else {
                let sig = self
                    .tcx
                    .fn_sig(drop.did)
                    .instantiate_identity()
                    .skip_binder();
                let ty::Adt(_, formals) = sig.inputs()[0].peel_refs().kind() else {
                    return Err("expected a record destructor".into());
                };
                let mut specialization = Vec::new();
                for (formal, actual) in formals.iter().zip(args.iter()) {
                    let (Some(param), Some(value)) = (formal.as_type(), actual.as_type()) else {
                        return Err("only scalar type arguments are supported in Drop".into());
                    };
                    let ty::Param(p) = param.kind() else {
                        return Err("expected a generic Drop implementation".into());
                    };
                    specialization.push(super::specialize::argument(
                        self.tcx,
                        drop.did,
                        p.index as usize,
                        value,
                    )?);
                }
                specialization.sort_by_key(|arg| arg.index);
                Callee::Apply {
                    function,
                    bindings: Vec::new(),
                    specialization,
                }
            };
            calls.push(drop.did);
            return Ok(Some(callee));
        }
        Ok(None)
    }

    /// Follow the same declaration order for tuples, closure captures
    /// and structures. Rustc layout offsets need not be in this order.
    /// Classify with the actual field type, including generic arguments.
    fn drop_glue(
        &self,
        place: Address,
        ty: ty::Ty<'tcx>,
        calls: &mut Vec<super::DefId>,
        out: &mut Vec<(Address, Option<Callee>)>,
    ) -> Check<()> {
        if !ty.needs_drop(self.tcx, self.env) {
            return Ok(());
        }
        if crate::layout::boxed(self.tcx, ty).is_some() {
            out.push((place, None));
            return Ok(());
        }
        if let Some(drop) = self.destructor(ty, calls)? {
            // Drop::drop borrows the complete object. The compiler
            // follows it with each field's own glue in declaration order.
            out.push((place.clone(), Some(drop)));
        }
        let fields = match ty.kind() {
            ty::Tuple(fs) => fs.iter().collect::<Vec<_>>(),
            ty::Closure(_, args) => args.as_closure().upvar_tys().iter().collect(),
            ty::Adt(def, args) if def.is_struct() => def
                .non_enum_variant()
                .fields
                .iter()
                .map(|f| {
                    self.tcx
                        .try_normalize_erasing_regions(self.env, f.ty(self.tcx, args))
                        .map_err(|_| format!("{ty}: cannot resolve field type for drop"))
                })
                .collect::<Check<_>>()?,
            _ => return Err(format!("unsupported drop glue for {ty}")),
        };
        for (i, field) in fields.into_iter().enumerate() {
            self.drop_glue(place.field(i), field, calls, out)?;
        }
        Ok(())
    }

    /// MIR here still contains drops after moves. Branch-specific flags
    /// are checked independently at each projected place by the semantics.
    fn destroy(
        &self,
        p: Place<'tcx>,
        target: usize,
        extra: &mut Expansion<'_>,
        calls: &mut Vec<super::DefId>,
    ) -> Check<Option<Terminator<Callee>>> {
        let mut steps = Vec::new();
        self.drop_glue(
            self.place(p)?.0,
            p.ty(self.body, self.tcx).ty,
            calls,
            &mut steps,
        )?;
        let mut next = target;
        while let Some((addr, destructor)) = steps.pop() {
            let term = match destructor {
                Some(f) => Terminator::Destroy(f, addr, next),
                None => Terminator::Drop(addr, next),
            };
            if steps.is_empty() {
                return Ok(Some(term));
            }
            next = extra.append(Vec::new(), term);
        }
        Ok(None)
    }

    pub(super) fn owned_terminator(
        &self,
        bb: mir::BasicBlock,
        t: &T<'tcx>,
        extra: &mut Expansion<'_>,
        calls: &mut Vec<super::DefId>,
    ) -> Check<Option<Terminator<Callee>>> {
        if let Some(take) = self.takes.get(&bb) {
            let T::Call {
                destination,
                target: Some(target),
                ..
            } = t
            else {
                return Err("missing Option::take call".into());
            };
            let loan = address(take.holder.index(), true);
            let clear = Statement::StoreMember(loan.clone(), take.field.clone(), number(0));
            let next = extra.append(vec![clear], Terminator::Goto(target.index()));
            return Ok(Some(Terminator::LoadMember(
                loan,
                take.field.clone(),
                self.place(*destination)?.0,
                next,
            )));
        }
        if let T::Call {
            func,
            args,
            destination,
            target: Some(target),
            ..
        } = t
            && let Some((def, _)) = func.const_fn_def()
            && let [arg] = &args[..]
        {
            if self.tcx.def_kind(def) == DefKind::AssocFn
                && self.tcx.item_name(def).as_str() == "new"
                && let imp = self.tcx.parent(def)
                && matches!(self.tcx.def_kind(imp), DefKind::Impl { of_trait: false })
                && self
                    .tcx
                    .try_normalize_erasing_regions(
                        ty::TypingEnv::fully_monomorphized(),
                        self.tcx.type_of(imp).instantiate_identity(),
                    )
                    .is_ok_and(|ty| matches!(ty.kind(), ty::Adt(def, _) if def.is_box()))
            {
                return Ok(Some(Terminator::NewBox(
                    self.operand(&arg.node)?,
                    self.place(*destination)?.0,
                    target.index(),
                )));
            }
            if self.tcx.is_diagnostic_item(rustc_span::sym::mem_drop, def)
                && let MirOperand::Move(place) = arg.node
                && !self.reference(place.local)
            {
                return self.destroy(place, target.index(), extra, calls);
            }
        }
        if let T::Drop { place, target, .. } = t {
            // Pre-elaboration MIR still has drop terminators for T when
            // this verified instance substitutes a trivially dropped type.
            if !place
                .ty(self.body, self.tcx)
                .ty
                .needs_drop(self.tcx, self.env)
            {
                return Ok(Some(Terminator::Goto(target.index())));
            }
            if let Some(field) = self.member(*place)? {
                let check = address(extra.scratch(field.ty.clone()), false);
                let next =
                    extra.append(Vec::new(), Terminator::Drop(check.clone(), target.index()));
                return Ok(Some(Terminator::LoadMember(
                    address(place.local.index(), false),
                    field,
                    check,
                    next,
                )));
            }
            return self.destroy(*place, target.index(), extra, calls);
        }
        Ok(None)
    }
}
