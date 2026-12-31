//! A thin reference can retain a loan of an entire owner. A prefix
//! reference shares its box address. An array element stores a distinct
//! checked address, with the lifetime of the enclosing record.
use super::{
    AggregateKind, Check, Frame, Location, MirOperand, Place, ProjectionElem as P, R, S, Statement,
    T, TyCtxt, TypingEnv, address, mir, number, rust_type_in, ty,
};
use crate::layout::{boxed, nominal};
use std::collections::{BTreeMap, HashMap};
use svr_ir::cfg::IndexBase;
use svr_ir::types::{Field, Layout, RustType, TypeKind};

type Ty<'tcx> = ty::Ty<'tcx>;

fn mutable(t: Ty<'_>) -> Option<Ty<'_>> {
    match t.kind() {
        ty::Ref(_, inner, m) if m.is_mut() => Some(inner),
        _ => None,
    }
}

fn optional<'tcx>(tcx: TyCtxt<'tcx>, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
    let ty::Adt(def, args) = t.kind() else {
        return None;
    };
    if tcx.lang_items().option_type() != Some(def.did()) {
        return None;
    }
    mutable(args.type_at(0))
}

fn payload(p: Place<'_>) -> bool {
    matches!(p.projection[..], [P::Downcast(_, v), P::Field(f,_)] if v.index() == 1 && f.index() == 0)
}

fn downcast(p: Place<'_>) -> bool {
    matches!(p.projection[..], [P::Deref, P::Downcast(_, v), P::Field(f,_)] if v.index() == 1 && f.index() == 0)
}

fn projection<'tcx>(
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    reference: Ty<'tcx>,
    lenders: impl Iterator<Item = Ty<'tcx>>,
) -> Check<RustType> {
    let mut lenders = lenders.filter(|t| t.is_ref());
    let root = lenders
        .next()
        .and_then(mutable)
        .ok_or("missing mutable lender")?;
    if lenders.next().is_some() {
        return Err("ambiguous lender for optional reference".into());
    }
    let value = optional(tcx, reference).ok_or("expected Option<&mut T>")?;
    let layout = tcx
        .layout_of(env.as_query_input(reference))
        .map_err(|_| "unknown optional reference layout")?;
    if layout.size.bytes() != 8 || layout.align.bytes() != 8 {
        return Err("expected a thin optional reference".into());
    }
    let Some((inner, true)) = boxed(tcx, root) else {
        let owner = rust_type_in(tcx, env, root)?;
        let element = rust_type_in(tcx, env, value)?;
        let TypeKind::Struct(_, fields, _) = &owner.kind else {
            return Err("expected a loan of an optional box or a buffer record".into());
        };
        if !fields
            .iter()
            .any(|f| matches!(&f.ty.kind, TypeKind::DataPtr(true,t) if **t == element))
        {
            return Err("lending record has no matching buffer".into());
        }
        return Ok(RustType {
            kind: TypeKind::ElementLoan(Box::new(owner), Box::new(element), true),
            layout: Layout { size: 8, align: 8 },
        });
    };
    let ty::Adt(def, args) = inner.kind() else {
        return Err("expected a boxed record".into());
    };
    if !def.is_struct() || !def.repr().c() || def.repr().packed() || def.has_dtor(tcx) {
        return Err("a stable field prefix requires an unpacked repr(C) record".into());
    }
    let field = def
        .non_enum_variant()
        .fields
        .iter()
        .next()
        .ok_or("empty boxed record")?;
    let field = tcx
        .try_normalize_erasing_regions(env, field.ty(tcx, args))
        .map_err(|_| "cannot resolve first field")?;
    if field != value {
        return Err("expected a thin reference to the first field".into());
    }
    Ok(RustType {
        kind: TypeKind::Projected(nominal(tcx, inner)?, nominal(tcx, value)?, true),
        layout: Layout { size: 8, align: 8 },
    })
}

#[derive(Default)]
pub(super) struct Projections {
    pub(super) types: BTreeMap<mir::Local, RustType>,
    elements: HashMap<Location, (mir::Local, mir::Local)>,
}

impl Projections {
    /// Record only aliases whose origin can be reconstructed from MIR.
    /// Simple copies of a reference register are handled separately by
    /// the transfer rule. No debug labels or variable names are needed.
    pub(super) fn collect<'tcx>(
        tcx: TyCtxt<'tcx>,
        env: TypingEnv<'tcx>,
        body: &mir::Body<'tcx>,
    ) -> Check<Self> {
        let ty = |l: mir::Local| body.local_decls[l].ty;
        let mut plan = Self::default();
        if optional(tcx, body.return_ty()).is_some() {
            plan.types.insert(
                mir::RETURN_PLACE,
                projection(tcx, env, body.return_ty(), body.args_iter().map(ty))?,
            );
        }
        let mut fields = Vec::new();
        for (block, data) in body.basic_blocks.iter_enumerated() {
            if let T::Call {
                destination, args, ..
            } = &data.terminator.kind
                && destination.projection.is_empty()
                && optional(tcx, ty(destination.local)).is_some()
            {
                let result = projection(
                    tcx,
                    env,
                    ty(destination.local),
                    args.iter().map(|a| a.node.ty(body, tcx)),
                )?;
                plan.insert(destination.local, result)?;
            }
            for (index, s) in data.statements.iter().enumerate() {
                let S::Assign(pair) = &s.kind else { continue };
                let (dest, r) = &**pair;
                if !dest.projection.is_empty() {
                    continue;
                }
                match r {
                    // rustc does not issue a loan for the raw dereference.
                    // Fuse only an immediately following mutable reborrow.
                    // Its real NLL site carries the check and reservation.
                    R::Ref(_, mir::BorrowKind::Mut { .. }, p)
                        if matches!(p.projection[..], [P::Deref])
                            && ty(p.local).is_raw_ptr()
                            && let Some(ret) = plan.types.get(&mir::RETURN_PLACE)
                            && let TypeKind::ElementLoan(root, el, true) = &ret.kind =>
                    {
                        let next = index + 1;
                        let Some(S::Assign(pair)) = data.statements.get(next).map(|s| &s.kind)
                        else {
                            return Err("expected immediate element reborrow".into());
                        };
                        let (dest2, R::Ref(_, mir::BorrowKind::Mut { .. }, src)) = &**pair else {
                            return Err("expected immediate element reborrow".into());
                        };
                        if src.local != dest.local
                            || !matches!(src.projection[..], [P::Deref])
                            || !dest2.projection.is_empty()
                        {
                            return Err("unexpected element reborrow".into());
                        }
                        let lender = body
                            .args_iter()
                            .find(|l| ty(*l).is_ref())
                            .ok_or("missing lender")?;
                        plan.elements.insert(
                            Location {
                                block,
                                statement_index: next,
                            },
                            (lender, p.local),
                        );
                        plan.insert(
                            dest2.local,
                            RustType {
                                kind: TypeKind::ElementLoan(root.clone(), el.clone(), false),
                                layout: ret.layout.clone(),
                            },
                        )?;
                    }
                    R::Ref(_, mir::BorrowKind::Mut { .. }, p)
                        if downcast(*p)
                            && mutable(ty(p.local))
                                .and_then(|t| boxed(tcx, t))
                                .is_some_and(|(_, n)| n) =>
                    {
                        plan.insert(dest.local, rust_type_in(tcx, env, ty(p.local))?)?;
                    }
                    R::Ref(_, mir::BorrowKind::Mut { .. }, p)
                        if matches!(p.projection[..], [P::Deref,P::Deref,P::Field(i,_)] if i.index()==0)
                            && let Some((inner, false)) =
                                mutable(ty(p.local)).and_then(|t| boxed(tcx, t)) =>
                    {
                        let ty::Adt(d, _) = inner.kind() else {
                            continue;
                        };
                        if !d.repr().c() || d.repr().packed() {
                            return Err("projection needs a stable field prefix".into());
                        }
                        let value = mutable(ty(dest.local)).ok_or("expected a mutable field")?;
                        let id = nominal(tcx, inner)?;
                        plan.insert(
                            dest.local,
                            RustType {
                                kind: TypeKind::Projected(id, nominal(tcx, value)?, false),
                                layout: Layout { size: 8, align: 8 },
                            },
                        )?;
                    }
                    R::Ref(_, mir::BorrowKind::Mut { .. }, p)
                        if matches!(p.projection[..], [P::Deref]) =>
                    {
                        fields.push((dest.local, p.local))
                    }
                    R::Use(MirOperand::Move(p), _)
                        if payload(*p) && optional(tcx, ty(p.local)).is_some() =>
                    {
                        fields.push((dest.local, p.local))
                    }
                    _ => {}
                }
            }
        }
        // MIR block order need not be dominance order.
        loop {
            let before = plan.types.len();
            for &(dst, src) in &fields {
                if let Some(t) = plan.types.get(&src) {
                    let kind = match &t.kind {
                        TypeKind::Projected(root, el, _) => {
                            TypeKind::Projected(root.clone(), el.clone(), false)
                        }
                        TypeKind::ElementLoan(root, el, _) => {
                            TypeKind::ElementLoan(root.clone(), el.clone(), false)
                        }
                        _ => continue,
                    };
                    plan.insert(
                        dst,
                        RustType {
                            kind,
                            layout: t.layout.clone(),
                        },
                    )?;
                }
            }
            if before == plan.types.len() {
                return Ok(plan);
            }
        }
    }

    fn insert(&mut self, dst: mir::Local, t: RustType) -> Check<()> {
        if self.types.get(&dst).is_some_and(|old| *old != t) {
            return Err("inconsistent projected reference type".into());
        }
        self.types.insert(dst, t);
        Ok(())
    }
}

impl<'tcx> Frame<'_, 'tcx> {
    fn prefix_access(&self, p: Place<'tcx>) -> Check<Option<Field>> {
        let Some(t) = self.projections.types.get(&p.local) else {
            return Ok(None);
        };
        if !matches!(t.kind, TypeKind::Projected(_, _, false))
            || !matches!(p.projection[..], [P::Deref])
        {
            return Ok(None);
        }
        let inner =
            mutable(self.body.local_decls[p.local].ty).ok_or("expected a mutable reference")?;
        if !inner.is_integral() && !inner.is_bool() {
            return Err("only a concrete scalar may be read through this projection".into());
        }
        Ok(Some(Field {
            offset: 0,
            ty: rust_type_in(self.tcx, self.env, inner)?,
        }))
    }

    pub(super) fn projection_statement(
        &self,
        loc: Location,
        dst: Place<'tcx>,
        r: &R<'tcx>,
    ) -> Check<Option<Statement>> {
        let following = Location {
            statement_index: loc.statement_index + 1,
            ..loc
        };
        if self.projections.elements.contains_key(&following) && !self.reservations.contains(&loc) {
            return Ok(Some(Statement::Nop));
        }
        if let Some(&(lender, pointer)) = self.projections.elements.get(&loc) {
            if !self.reservations.contains(&loc) {
                return Err("element reborrow lacks a compiler loan".into());
            }
            let (base, index) = self.buffer(Place::from(pointer))?;
            return Ok(Some(Statement::LendIndex(
                dst.local.index(),
                lender.index(),
                base,
                index,
            )));
        }
        let target = self.projections.types.get(&dst.local);
        if dst.projection.is_empty()
            && let Some(t) = target
        {
            match (&t.kind, r) {
                (TypeKind::Mutable(_), R::Ref(_, mir::BorrowKind::Mut { .. }, p))
                    if downcast(*p) && self.reservations.contains(&loc) =>
                {
                    return Ok(Some(Statement::Borrow(
                        dst.local.index(),
                        address(p.local.index(), true),
                    )));
                }
                (
                    TypeKind::Projected(_, _, false) | TypeKind::ElementLoan(_, _, false),
                    R::Ref(_, mir::BorrowKind::Mut { .. }, p),
                ) if self.reservations.contains(&loc)
                    && (matches!(p.projection[..], [P::Deref])
                        || matches!(p.projection[..],[P::Deref,P::Deref,P::Field(i,_)] if i.index()==0)) =>
                {
                    return Ok(Some(Statement::BorrowPrefix(
                        dst.local.index(),
                        p.local.index(),
                    )));
                }
                (
                    TypeKind::Projected(_, _, false) | TypeKind::ElementLoan(_, _, false),
                    R::Use(MirOperand::Move(p), _),
                ) if payload(*p) => {
                    return Ok(Some(Statement::Unpack(p.local.index(), dst.local.index())));
                }
                (
                    TypeKind::Projected(_, _, true) | TypeKind::ElementLoan(_, _, true),
                    R::Aggregate(kind, ops),
                ) if dst.local == mir::RETURN_PLACE
                    && let AggregateKind::Adt(id, v, ..) = &**kind
                    && Some(*id) == self.tcx.lang_items().option_type() =>
                {
                    return match (v.index(), ops.raw.as_slice()) {
                        (0, []) => Ok(Some(Statement::Assign(address(0, false), vec![number(0)]))),
                        (1, [MirOperand::Move(p)]) if p.projection.is_empty() => {
                            Ok(Some(Statement::Pack(p.local.index())))
                        }
                        _ => Err("invalid projected option".into()),
                    };
                }
                _ => return Err("unsupported projected reference assignment".into()),
            }
        }
        if let R::Discriminant(p) = r
            && p.projection.is_empty()
            && self.projections.types.get(&p.local).is_some_and(|t| {
                matches!(
                    t.kind,
                    TypeKind::Projected(_, _, true) | TypeKind::ElementLoan(_, _, true)
                )
            })
        {
            return Ok(Some(Statement::IsSome(
                self.place(dst)?.0,
                address(p.local.index(), false),
            )));
        }
        let element = |place: Place<'tcx>| {
            matches!(place.projection[..], [P::Deref])
                && self
                    .projections
                    .types
                    .get(&place.local)
                    .is_some_and(|t| matches!(t.kind, TypeKind::ElementLoan(_, _, false)))
        };
        if let R::Use(MirOperand::Copy(p) | MirOperand::Move(p), _) = r
            && element(*p)
        {
            return Ok(Some(Statement::LoadIndex(
                self.place(dst)?.0,
                IndexBase::Element(p.local.index()),
                number(0),
            )));
        }
        if element(dst) {
            let R::Use(op, _) = r else {
                return Err("expected a scalar element value".into());
            };
            return Ok(Some(Statement::StoreIndex(
                IndexBase::Element(dst.local.index()),
                number(0),
                self.operand(op)?,
            )));
        }
        if let R::Use(MirOperand::Copy(p) | MirOperand::Move(p), _) = r
            && let Some(field) = self.prefix_access(*p)?
        {
            return Ok(Some(Statement::ReadMember(
                self.place(dst)?.0,
                address(p.local.index(), true),
                field,
            )));
        }
        if let Some(field) = self.prefix_access(dst)? {
            let R::Use(op, _) = r else {
                return Err("expected a scalar operand for projected write".into());
            };
            return Ok(Some(Statement::StoreMember(
                address(dst.local.index(), true),
                field,
                self.operand(op)?,
            )));
        }
        Ok(None)
    }
}
