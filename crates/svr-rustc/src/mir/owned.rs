//! Owned pointer accesses. A loan immediately consumed by Option::take
//! conservatively reserves the entire box until the original MIR end point.
//! Load, overwrite, and conditional drop remain distinct checked steps.
//! Append expansion blocks so no original location is renumbered.
use super::{
    Address, Block, Callee, Check, Frame, Location, MirOperand, Place, ProjectionElem, R, S, Shape,
    Statement, T, Terminator, address, mir, number, rust_type_in, ty,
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

pub(super) struct Expansion<'a> {
    first: usize,
    local: usize,
    locals: &'a mut Vec<RustType>,
    pub(super) blocks: Vec<Block<Callee>>,
}

impl<'a> Expansion<'a> {
    pub(super) fn new(body: &mir::Body<'_>, locals: &'a mut Vec<RustType>) -> Self {
        Self {
            first: body.basic_blocks.len(),
            local: body.arg_count + 1,
            locals,
            blocks: Vec::new(),
        }
    }
    fn append(&mut self, statements: Vec<Statement>, terminator: Terminator<Callee>) -> usize {
        let n = self.first + self.blocks.len();
        self.blocks.push(Block {
            statements,
            terminator,
        });
        n
    }
    /// MIR still contains structural drop glue before drop elaboration.
    /// Preserve declaration order, including partially moved aggregates.
    /// The semantics checks initialization at each individual drop.
    fn drop_glue(
        &mut self,
        place: Address,
        shape: &Shape,
        target: usize,
    ) -> Option<Terminator<Callee>> {
        fn leaves(place: Address, shape: &Shape, out: &mut Vec<Address>) {
            match shape {
                Shape::Boxed { .. } => out.push(place),
                Shape::Tuple(fields) | Shape::Struct(_, fields) => {
                    for (i, field) in fields.iter().enumerate() {
                        leaves(place.field(i), field, out);
                    }
                }
                _ => {}
            }
        }
        let mut owners = Vec::new();
        leaves(place, shape, &mut owners);
        let (first, rest) = owners.split_first()?;
        let mut next = target;
        for field in rest.iter().rev() {
            next = self.append(Vec::new(), Terminator::Drop(field.clone(), next));
        }
        Some(Terminator::Drop(first.clone(), next))
    }
    fn scratch(&mut self, ty: RustType) -> usize {
        let n = self.local + self.locals.len();
        self.locals.push(ty);
        n
    }
}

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

    pub(super) fn owned_terminator(
        &self,
        bb: mir::BasicBlock,
        t: &T<'tcx>,
        extra: &mut Expansion<'_>,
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
                let (place, shape) = self.place(place)?;
                return Ok(extra.drop_glue(place, shape, target.index()));
            }
        }
        if let T::Drop { place, target, .. } = t {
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
            let (place, shape) = self.place(*place)?;
            return Ok(extra.drop_glue(place, shape, target.index()));
        }
        Ok(None)
    }
}
