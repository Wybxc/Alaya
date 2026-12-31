//! Lower the borrow checker's own MIR, before optimization. Index every
//! statement, including erased bookkeeping. A terminator is at statements.len().
mod allocation;
mod arrays;
mod atomic;
mod buffers;
mod closures;
mod operations;
mod owned;
mod projections;
mod shared;
mod slices;
mod specialize;
mod unwind;
use super::layout::{Shape, rust_type_in};
use crate::{Check, identity};
use operations::Operations;

use rustc_borrowck::consumers::{
    BodyWithBorrowckFacts, TwoPhaseActivation, calculate_borrows_out_of_scope_at_location,
};
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_middle::{
    mir::{
        self, AggregateKind, BinOp, Location, Operand as MirOperand, Place, ProjectionElem,
        Rvalue as R, StatementKind as S, TerminatorKind as T, UnOp, VarDebugInfoContents,
    },
    ty::{self, TyCtxt, TypingEnv},
};
use rustc_mir_dataflow::{Analysis, impls::MaybeUninitializedPlaces, move_paths::MoveData};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use svr_ir::{
    annotation::{Annotations, Loan},
    cfg::{
        Argument, Arithmetic, Block, Callee, Constant, Destination, ExtractedBody as Graph,
        LoanArgument, Operand, Place as LocationRef, Projection, RegisterResult, Statement,
        Terminator, number,
    },
    contract::Contract,
    linking::ExtractedProcedure,
    types::{RustType, Signature, bin},
};

pub(crate) struct Body {
    pub args: Vec<Shape>,
    pub result: Shape,
    pub function: ExtractedProcedure,
    pub calls: Vec<DefId>,
    pub markers: Vec<Marker>,
    pub specialization: Vec<svr_ir::types::TypeArgument>,
}

pub(crate) struct Marker {
    pub key: LocalDefId,
    pub block: usize,
    pub index: usize,
    pub bindings: BTreeMap<String, (Address, Shape)>,
    pub visible: Vec<LocationRef>,
    pub result: Shape,
}

pub(crate) type Address = LocationRef;

fn address(local: usize, indirect: bool) -> Address {
    Address {
        local,
        projection: if indirect {
            vec![Projection::Deref]
        } else {
            vec![]
        },
    }
}

/// Only proof visibility needs scalar leaves. An aggregate copy remains
/// one MIR operand, including when fields are reordered by rustc.
fn leaves(place: &Address, ty: &Shape, out: &mut Vec<Address>) {
    match ty {
        Shape::Array(fs) | Shape::Tuple(fs) | Shape::Struct(_, fs) => {
            for (i, field) in fs.iter().enumerate() {
                leaves(&place.field(i), field, out);
            }
        }
        Shape::Newtype(_, t) => leaves(&place.field(0), t, out),
        _ => out.push(place.clone()),
    }
}

/// An instruction requiring multiple checked steps gets a private
/// continuation after the original graph. MIR locations are stable,
/// including borrow activations, deaths and proof markers.
struct Expansion<'a> {
    first: usize,
    local: usize,
    locals: &'a mut Vec<RustType>,
    blocks: Vec<Block<Callee>>,
}

impl<'a> Expansion<'a> {
    fn new(body: &mir::Body<'_>, locals: &'a mut Vec<RustType>) -> Self {
        Self {
            first: body.basic_blocks.len(),
            local: body.arg_count + 1,
            locals,
            blocks: Vec::new(),
        }
    }
    fn scratch(&mut self, ty: RustType) -> usize {
        let n = self.local + self.locals.len();
        self.locals.push(ty);
        n
    }
    fn append(&mut self, statements: Vec<Statement>, terminator: Terminator<Callee>) -> usize {
        let n = self.first + self.blocks.len();
        self.blocks.push(Block {
            statements,
            terminator,
        });
        n
    }
}

struct Frame<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    body: &'a mir::Body<'tcx>,
    shapes: Vec<Shape>,
    reservations: HashSet<Location>,
    operations: Operations,
    environments: std::collections::HashMap<u32, crate::spec::contract::Environment<'tcx>>,
    pointers: buffers::Pointers,
    layouts: allocation::Layouts,
    takes: owned::Takes,
    projections: projections::Projections,
    lengths: slices::Lengths<'tcx>,
}

impl<'tcx> Frame<'_, 'tcx> {
    fn reference(&self, l: mir::Local) -> bool {
        self.body.local_decls[l].ty.is_ref()
    }

    fn place(&self, p: Place<'tcx>) -> Check<(Address, &Shape)> {
        if self.slice(p.local) {
            return Err("a mutable slice must be indexed".into());
        }
        if self.body.local_decls[p.local].ty.is_fn_ptr() {
            return Err("operation arguments can only be copied or called".into());
        }
        self.pointers.check_place(p.local)?;
        let local = p.local.index();
        let mut shape = &self.shapes[local];
        let mut projections = p.projection.iter();
        let mut address = if self.reference(p.local) {
            if !matches!(projections.next(), Some(ProjectionElem::Deref)) {
                return Err("a reference must be dereferenced or transferred".into());
            }
            address(local, true)
        } else {
            address(local, false)
        };
        for projection in projections {
            let i = match (projection, shape) {
                (ProjectionElem::Field(f, _), _) => f.index(),
                (
                    ProjectionElem::ConstantIndex {
                        offset,
                        from_end,
                        min_length,
                    },
                    Shape::Array(fields),
                ) if min_length <= fields.len() as u64 => {
                    if from_end {
                        fields
                            .len()
                            .checked_sub(offset as usize)
                            .ok_or("invalid suffix projection")?
                    } else {
                        offset as usize
                    }
                }
                _ => return Err("unsupported place projection".into()),
            };
            let (_, item) = shape.field(i)?;
            address = address.field(i);
            shape = item;
        }
        Ok((address, shape))
    }

    fn operand(&self, op: &MirOperand<'tcx>) -> Check<Operand> {
        match op {
            MirOperand::Copy(p) => Ok(Operand::Read(self.place(*p)?.0)),
            MirOperand::Move(p) if self.some_payload(*p) => {
                Ok(Operand::Move(address(p.local.index(), false)))
            }
            MirOperand::Move(p) => Ok(Operand::Move(self.place(*p)?.0)),
            MirOperand::Constant(c) => {
                let shape = Shape::of(self.tcx, c.const_.ty())?;
                if shape.width() == 0 {
                    return Ok(Operand::Unit);
                }
                if matches!(shape, Shape::Enum(_, 1)) {
                    return Ok(number(0));
                }
                let v = c
                    .const_
                    .try_eval_bits(self.tcx, TypingEnv::fully_monomorphized())
                    .ok_or("expected a scalar constant")?;
                Ok(Operand::Int(shape.literal(v)?))
            }
            _ => Err("unsupported MIR operand".into()),
        }
    }

    fn rhs(&self, r: &R<'tcx>, dest: &Shape) -> Check<Vec<Operand>> {
        let one = |op| self.operand(op);
        let expr = match r {
            R::Use(op, _) => self.operand(op)?,
            // Widening is the identity on mathematical observations.
            // The destination is still encoded at its own machine width.
            R::Cast(mir::CastKind::IntToInt, op, _) => {
                let source = Shape::in_env(self.tcx, self.env, op.ty(self.body, self.tcx))?;
                let (Shape::Int { bits: a, signed: x }, Shape::Int { bits: b, signed: y }) =
                    (&source, dest)
                else {
                    return Err("expected an integer cast".into());
                };
                if !(x == y && a <= b || !x && *y && a < b) {
                    return Err("integer cast may truncate or change sign".into());
                }
                self.operand(op)?
            }
            R::UnaryOp(UnOp::Not, op) if *dest == Shape::Bool => {
                bin(Operand::Eq, one(op)?, number(0))
            }
            R::BinaryOp(op, args) => {
                use BinOp::*;
                let a = one(&args.0)?;
                let b = one(&args.1)?;
                match op {
                    Eq => bin(Operand::Eq, a, b),
                    Ne => bin(Operand::Ne, a, b),
                    Le => bin(Operand::Le, a, b),
                    Lt => bin(Operand::Lt, a, b),
                    Ge => bin(Operand::Le, b, a),
                    Gt => bin(Operand::Lt, b, a),
                    BitAnd if *dest == Shape::Bool => bin(Operand::And, a, b),
                    BitOr if *dest == Shape::Bool => bin(Operand::Or, a, b),
                    _ => return Err(format!("unsupported MIR binary operator {op:?}")),
                }
            }
            R::Repeat(op, _) if let Shape::Array(fields) = dest => {
                // A Copy operand is evaluated once. Keep a consumption of
                // its MIR temporary on the last use only.
                let value = one(op)?;
                let copy = match &value {
                    Operand::Move(p) => Operand::Read(p.clone()),
                    x => x.clone(),
                };
                let mut values = vec![copy; fields.len()];
                if let Some(last) = values.last_mut() {
                    *last = value;
                }
                return Ok(values);
            }
            R::Aggregate(kind, ops) => match &**kind {
                AggregateKind::Array(_) if matches!(dest, Shape::Array(_)) => {
                    return ops.iter().map(one).collect();
                }
                AggregateKind::Tuple => return ops.iter().map(one).collect(),
                AggregateKind::Adt(id, variant, ..)
                    if self.tcx.lang_items().option_type() == Some(*id)
                        && matches!(dest, Shape::Boxed { nullable: true, .. }) =>
                {
                    match (variant.index(), ops.raw.as_slice()) {
                        (0, []) => number(0),
                        (1, [op]) => one(op)?,
                        _ => return Err("invalid Option constructor".into()),
                    }
                }
                AggregateKind::Closure(id, _) | AggregateKind::Adt(id, ..) if matches!(dest, Shape::Newtype(owner,_) | Shape::Struct(owner,_) if id==owner) =>
                {
                    return ops.iter().map(one).collect();
                }
                AggregateKind::Adt(id, variant, ..)
                    if ops.is_empty() && matches!(dest, Shape::Enum(owner,_) if id==owner) =>
                {
                    number(variant.index())
                }
                _ => return Err("unsupported aggregate in Rust body".into()),
            },
            R::Discriminant(p) => {
                let (base, shape) = self.place(*p)?;
                if !matches!(shape, Shape::Enum(..)) {
                    return Err("expected an enum discriminant".into());
                }
                Operand::Read(base)
            }
            _ => return Err(format!("unsupported MIR instruction {r:?}")),
        };
        Ok(vec![expr])
    }

    fn bindings(&self, mut scope: mir::SourceScope) -> BTreeMap<String, (Address, Shape)> {
        let mut names = BTreeMap::new();
        loop {
            for d in &self.body.var_debug_info {
                if d.source_info.scope != scope {
                    continue;
                }
                let VarDebugInfoContents::Place(place) = d.value else {
                    continue;
                };
                let entry = if self.reference(place.local) && place.projection.is_empty() {
                    let i = place.local.index();
                    (address(i, !self.slice(place.local)), self.shapes[i].clone())
                } else if let Ok((a, shape)) = self.place(place) {
                    (a, shape.clone())
                } else {
                    continue;
                };
                names.entry(d.name.to_string()).or_insert(entry);
            }
            let Some(parent) = self.body.source_scopes[scope].parent_scope else {
                break;
            };
            scope = parent;
        }
        names
    }

    /// A proof marker never borrows a Rust variable, so rustc does not see
    /// its reads. Recover the initialized subset of the lexical bindings
    /// with the same move analysis as borrowck. The deepest move path for
    /// each scalar wins, which permits reads of a disjoint unmoved field.
    fn visible_places(&self, sites: &mut [Marker]) -> Check<()> {
        if sites.is_empty() {
            return Ok(());
        }
        let moves = MoveData::gather_moves(self.body, self.tcx, |_| true);
        let mut paths = BTreeMap::new();
        for (index, path) in moves.move_paths.iter_enumerated() {
            let p = path.place;
            let (start, ty) = if self.reference(p.local) && p.projection.is_empty() {
                (
                    address(p.local.index(), !self.slice(p.local)),
                    &self.shapes[p.local.index()],
                )
            } else if let Ok(place) = self.place(p) {
                place
            } else {
                continue;
            };
            let mut fields = Vec::new();
            leaves(&start, ty, &mut fields);
            for addr in fields {
                let depth = p.projection.len();
                if paths.get(&addr).is_none_or(|&(prior, _)| prior < depth) {
                    paths.insert(addr, (depth, index));
                }
            }
        }
        let mut cursor = MaybeUninitializedPlaces::new(self.tcx, self.body, &moves)
            .iterate_to_fixpoint(self.tcx, self.body, None)
            .into_results_cursor(self.body);
        for site in sites {
            cursor.seek_before_primary_effect(Location {
                block: mir::BasicBlock::from_usize(site.block),
                statement_index: site.index,
            });
            let mut visible = BTreeSet::new();
            for (base, ty) in site.bindings.values() {
                let mut fields = Vec::new();
                leaves(base, ty, &mut fields);
                for addr in fields {
                    let &(_, path) = paths
                        .get(&addr)
                        .ok_or("missing move path at proof marker")?;
                    if !cursor.get().contains(path) {
                        visible.insert(addr);
                    }
                }
            }
            site.visible = visible.into_iter().collect();
        }
        Ok(())
    }

    fn statement(
        &self,
        loc: Location,
        stmt: &mir::Statement<'tcx>,
        sites: &mut Vec<Marker>,
    ) -> Check<Statement> {
        let S::Assign(pair) = &stmt.kind else {
            return match stmt.kind {
                S::StorageLive(l) => Ok(Statement::StorageLive(l.index())),
                S::StorageDead(l) => Ok(Statement::StorageDead(l.index())),
                S::FakeRead(..) | S::AscribeUserType(..) | S::PlaceMention(_) | S::Nop => {
                    Ok(Statement::Nop)
                }
                _ => Err(format!("unsupported MIR statement {:?}", stmt.kind)),
            };
        };
        let (dest, r) = &**pair;
        if let Some(stmt) = self.projection_statement(loc, *dest, r)? {
            return Ok(stmt);
        }
        if let Some(stmt) = self.buffer_assignment(*dest, r)? {
            return Ok(stmt);
        }
        if let Some(stmt) = self.owned_assignment(loc, *dest, r)? {
            return Ok(stmt);
        }
        if let Some(stmt) = self.slice_assignment(*dest, r)? {
            return Ok(stmt);
        }
        if self.body.local_decls[dest.local].ty.is_fn_ptr() {
            // This copy or coercion was checked by Operations::check.
            // Its only runtime effect is reflected at each call target.
            return Ok(Statement::Nop);
        }
        if let R::Use(MirOperand::Constant(c), _) = r
            && let mir::Const::Unevaluated(u, _) = c.const_
            && let Some(key) = u.def.as_local()
            && self
                .tcx
                .opt_item_name(u.def)
                .is_some_and(|n| n.as_str() == "__ALAYA_PROOF")
            && crate::generated_by(self.tcx, key, &["proof"])
        {
            if !c.const_.ty().is_unit() {
                return Err("expected a zero-sized proof marker".into());
            }
            sites.push(Marker {
                key,
                block: loc.block.index(),
                index: loc.statement_index,
                bindings: self.bindings(stmt.source_info.scope),
                visible: Vec::new(),
                result: self.shapes[0].clone(),
            });
            return Ok(Statement::Marker);
        }
        // Raw pointers are confined to an exclusive, typed projection.
        // A pointer created from a loan must return through that register.
        if let R::RawPtr(mir::RawPtrKind::Mut, source) = r {
            let (from, ty) = self.place(*source)?;
            if !from.is_indirect()
                || !dest.projection.is_empty()
                || !self.body.local_decls[dest.local].ty.is_raw_ptr()
                || ty.width() != 1
            {
                return Err("unsupported raw projection".into());
            }
            return Ok(Statement::Raw(dest.local.index(), from));
        }
        if let R::Ref(_, mir::BorrowKind::Mut { .. } | mir::BorrowKind::Shared, source) = r {
            if self.pointers.loans.contains(&source.local) {
                if !matches!(r, R::Ref(_, mir::BorrowKind::Mut { .. }, _))
                    || !matches!(source.projection[..], [ProjectionElem::Deref])
                    || !dest.projection.is_empty()
                    || !self.reference(dest.local)
                    || self.reservations.contains(&loc)
                {
                    return Err("invalid raw reborrow".into());
                }
                return Ok(Statement::Recover(source.local.index(), dest.local.index()));
            }
            if !self.reservations.contains(&loc)
                && !(self.shared(source.local) && self.shared(dest.local))
            {
                return Err("untracked reference borrow".into());
            }
            if self.slice(source.local)
                && self.slice(dest.local)
                && matches!(source.projection[..], [ProjectionElem::Deref])
                && dest.projection.is_empty()
            {
                // The descriptor's origin is a live MIR loan. The callee
                // must receive exactly that data pointer and length.
                return Ok(Statement::Borrow(
                    dest.local.index(),
                    address(source.local.index(), false),
                ));
            }
            let (from, ty) = self.place(*source)?;
            if !dest.projection.is_empty() || !self.reference(dest.local) || ty.width() == 0 {
                return Err("expected a nonempty loan in a reference local".into());
            }
            return Ok(Statement::Borrow(dest.local.index(), from));
        }
        if let R::Use(MirOperand::Copy(src) | MirOperand::Move(src), _) = r
            && src.projection.is_empty()
            && dest.projection.is_empty()
            && self.shared(src.local)
            && self.shared(dest.local)
        {
            return Ok(Statement::Borrow(
                dest.local.index(),
                address(src.local.index(), true),
            ));
        }
        if let R::Use(MirOperand::Move(src), _) = r
            && self.reference(src.local)
            && src.projection.is_empty()
            && self.reference(dest.local)
            && dest.projection.is_empty()
        {
            return Ok(Statement::Transfer(src.local.index(), dest.local.index()));
        }
        let (base, shape) = self.place(*dest)?;
        // Keep the overflow flag as an executable result. Only the verified
        // mathematical summary may conclude that the flag is false.
        let arithmetic = |op, a, b, checked| {
            if shape.width() != 1 + usize::from(checked) {
                return Err("arithmetic destination width mismatch".into());
            }
            Ok(Statement::Arithmetic(base.clone(), op, a, b, checked))
        };
        if let R::UnaryOp(UnOp::Neg, arg) = r {
            return arithmetic(Arithmetic::Sub, number(0), self.operand(arg)?, false);
        }
        if let R::BinaryOp(op, args) = r {
            use BinOp::*;
            let kind = match op {
                Add | AddWithOverflow => Some(Arithmetic::Add),
                Sub | SubWithOverflow => Some(Arithmetic::Sub),
                Mul | MulWithOverflow => Some(Arithmetic::Mul),
                _ => None,
            };
            if let Some(kind) = kind {
                return arithmetic(
                    kind,
                    self.operand(&args.0)?,
                    self.operand(&args.1)?,
                    matches!(op, AddWithOverflow | SubWithOverflow | MulWithOverflow),
                );
            }
        }
        let values = self.rhs(r, shape)?;
        Ok(Statement::Assign(base, values))
    }

    fn terminator(
        &self,
        t: &T<'tcx>,
        calls: &mut Vec<DefId>,
        extra: &mut Expansion<'_>,
    ) -> Check<Terminator<Callee>> {
        Ok(match t {
            T::Return => Terminator::Return,
            // A checked diverging function still has a precondition and
            // a correctness mode. Panic entries and compiler intrinsics
            // continue to require their own rule or an impossible path.
            T::Call {
                target: None,
                func,
                destination,
                ..
            } if !destination.ty(self.body, self.tcx).ty.is_never()
                || !func.const_fn_def().is_some_and(|(id, _)| {
                    self.tcx.as_lang_item(id).is_none()
                        && !self
                            .tcx
                            .lang_items()
                            .panic_fn()
                            .is_some_and(|core| core.krate == id.krate)
                }) =>
            {
                Terminator::Unreachable
            }
            T::Unreachable | T::UnwindResume | T::UnwindTerminate { .. } => Terminator::Unreachable,
            T::Goto { target, .. }
            | T::FalseEdge {
                real_target: target,
                ..
            }
            | T::FalseUnwind {
                real_target: target,
                ..
            } => Terminator::Goto(target.index()),
            T::Assert {
                cond,
                expected,
                target,
                ..
            } => {
                let test = bin(
                    Operand::Eq,
                    self.operand(cond)?,
                    number(u8::from(*expected)),
                );
                Terminator::Assert(test, target.index())
            }
            T::SwitchInt { discr, targets } => {
                let key = self.operand(discr)?;
                let shape = Shape::of(self.tcx, discr.ty(self.body, self.tcx))?;
                let cases = targets
                    .iter()
                    .map(|(v, t)| Ok((Constant::Int(shape.literal(v)?), t.index())))
                    .collect::<Check<Vec<_>>>()?;
                Terminator::Switch(key, cases, targets.otherwise().index())
            }
            T::Call {
                func,
                args,
                destination,
                target,
                ..
            } => {
                if target.is_some()
                    && let Some(call) = self.closure_call(t, calls)?
                {
                    return Ok(call);
                }
                let mut operands = Vec::new();
                let mut bindings = Vec::new();
                for (i, arg) in args.iter().enumerate() {
                    if arg.node.ty(self.body, self.tcx).is_fn_ptr() {
                        bindings.push((i, &arg.node));
                        operands.push(Argument::Value(Operand::Unit));
                    } else if let MirOperand::Move(place) | MirOperand::Copy(place) = &arg.node
                        && place.projection.is_empty()
                        && self.reference(place.local)
                    {
                        let l = place.local.index();
                        let loan = if self.shared(place.local) {
                            LoanArgument::Shared(l)
                        } else {
                            if matches!(arg.node, MirOperand::Copy(_)) {
                                return Err("cannot copy a mutable loan".into());
                            }
                            LoanArgument::Mutable(l)
                        };
                        operands.push(Argument::Loan(loan));
                    } else {
                        operands.push(Argument::Value(self.operand(&arg.node)?));
                    }
                }
                let dest = if self.reference(destination.local) && destination.projection.is_empty()
                {
                    Destination::Register(RegisterResult::Reference(destination.local.index()))
                } else {
                    Destination::Place(self.place(*destination)?.0)
                };
                let callee = self.operations.bind(self.tcx, func, bindings, calls)?;
                let next = match target {
                    Some(target) => target.index(),
                    None => extra.append(Vec::new(), Terminator::Unreachable),
                };
                Terminator::Call(callee, operands, dest, next)
            }
            _ => return Err(format!("unsupported MIR terminator {t:?}")),
        })
    }
}

fn point(l: Location) -> [usize; 2] {
    [l.block.index(), l.statement_index]
}

fn pointee<'tcx>(tcx: TyCtxt<'tcx>, env: TypingEnv<'tcx>, ty: ty::Ty<'tcx>) -> Check<Shape> {
    match ty.kind() {
        ty::Ref(_, inner, _) => Shape::in_env(tcx, env, inner),
        _ => Shape::in_env(tcx, env, ty),
    }
}

pub(super) fn capture<'tcx>(
    tcx: TyCtxt<'tcx>,
    id: LocalDefId,
    facts: &BodyWithBorrowckFacts<'tcx>,
) -> Check<Body> {
    let body = &facts.body;
    if body.tainted_by_errors.is_some() {
        return Err("invalid MIR".into());
    }
    // Unsafe bodies still have to satisfy the same typed access rules.
    let env = TypingEnv::post_analysis_no_rigid_aliases(tcx, id);
    let environments = crate::spec::contract::environments(tcx, id)?;
    let (specialization, concrete) = specialize::body(tcx, id, body, &environments)?;
    let body = concrete.as_ref().unwrap_or(body);
    let model = |t| {
        crate::spec::contract::receiver(t)
            .and_then(|k| environments.get(&k))
            .map_or(t, |env| env.captures)
    };
    let panics = unwind::PanicSites::collect(tcx, body)?;
    let lengths = slices::lengths(tcx, body)?;
    let layouts = allocation::Layouts::collect(tcx, env, body)?;
    let pointers = buffers::Pointers::collect(tcx, body)?;
    let projections = projections::Projections::collect(tcx, env, body)?;
    let shapes = body
        .local_decls
        .iter_enumerated()
        .map(|(local, l)| {
            if panics.local(local) {
                return Ok(Shape::Tuple(Vec::new()));
            }
            if projections.types.contains_key(&local) {
                return Ok(Shape::Projected);
            }
            if slices::metadata_slot(l.ty) && local.index() > body.arg_count
                || slices::parameter(l.ty)
                || layouts.contains(local)
                || lengths.contains_key(&local)
            {
                Shape::in_env(tcx, env, tcx.types.usize)
            } else if let ty::RawPtr(inner, m) = l.ty.kind()
                && m.is_mut()
                && pointers.loans.contains(&local)
            {
                Shape::in_env(tcx, env, inner)
            } else {
                pointee(tcx, env, pointers.view(tcx, local, model(l.ty)))
            }
        })
        .collect::<Check<Vec<_>>>()?;
    let args = shapes[1..1 + body.arg_count].to_vec();
    let result = shapes[0].clone();
    let mut owners = 0;
    for l in body.args_iter() {
        if body.local_decls[l].ty.is_ref() && !slices::parameter(body.local_decls[l].ty) {
            if shapes[l.index()].width() == 0 {
                return Err("zero-sized reference input".into());
            }
            owners += 1;
        }
    }
    if matches!(body.return_ty().kind(), ty::Ref(_, _, m) if !m.is_mut()) {
        return Err("escaping shared references require a retained loan".into());
    }
    if body.return_ty().is_ref() && (owners != 1 || result.width() != 1) {
        return Err("returning a loan requires one input owner and a scalar projection".into());
    }
    let mut types = body.local_decls.iter_enumerated().map(|(local, d)| {
        if panics.local(local) {
            return rust_type_in(tcx, env, tcx.types.unit);
        }
        if let Some(t) = projections.types.get(&local) {
            return Ok(t.clone());
        }
        let t = if let Some(receiver) = lengths.get(&local) {
            match receiver {
                slices::Receiver::Slice(t) => *t,
                slices::Receiver::Array(_) => tcx.types.usize,
            }
        } else if layouts.contains(local)
            || (slices::metadata_slot(d.ty) && local.index() > body.arg_count)
        {
            tcx.types.usize
        } else {
            d.ty
        };
        if pointers.loans.contains(&local)
            && let ty::RawPtr(inner, _) = t.kind()
        {
            return Ok(RustType {
                kind: svr_ir::types::TypeKind::Raw(Box::new(rust_type_in(tcx, env, inner)?)),
                layout: svr_ir::types::Layout { size: 8, align: 8 },
            });
        }
        rust_type_in(tcx, env, pointers.view(tcx, local, model(t)))
    });
    let may_unwind = crate::spec::contract::may_unwind(tcx, id);
    if may_unwind && !tcx.sess.panic_strategy().unwinds() {
        return Err("may_unwind requires an unwinding target and panic=unwind".into());
    }
    let signature = Signature {
        may_unwind,
        result: types.next().ok_or("missing result local")??,
        parameters: types.by_ref().take(body.arg_count).collect::<Check<_>>()?,
    };
    if may_unwind && unwind::width(&signature.result).is_none() {
        return Err(
            "may_unwind requires a plain result composed of integers, booleans or unit".into(),
        );
    }
    let mut locals = types.collect::<Check<Vec<_>>>()?;
    let ends = calculate_borrows_out_of_scope_at_location(
        body,
        &facts.region_inference_context,
        &facts.borrow_set,
    );
    let mut reservations = HashSet::new();
    let mut events = Vec::new();
    for (idx, loan) in facts.borrow_set.iter_enumerated() {
        let loc = loan.reserve_location();
        let activation = match loan.activation_location() {
            TwoPhaseActivation::ActivatedAt(l) => Some(point(l)),
            TwoPhaseActivation::NotTwoPhase => None,
            TwoPhaseActivation::NotActivated => return Err("unactivated two-phase borrow".into()),
        };
        let mut deaths: Vec<_> = ends
            .iter()
            .filter(|(_, ids)| ids.contains(&idx))
            .map(|(l, _)| point(*l))
            .collect();
        deaths.sort();
        if !reservations.insert(loc) {
            return Err("multiple loans at one MIR point".into());
        }
        events.push(Loan {
            id: idx.index(),
            region: Some(loan.region().index()),
            issued: point(loc),
            activation,
            ends: deaths,
        });
    }
    let mut frame = Frame {
        tcx,
        env,
        body,
        shapes,
        reservations,
        operations: Operations::check(body)?,
        environments,
        lengths,
        pointers,
        layouts,
        takes: Default::default(),
        projections,
    };
    frame.register_takes(&mut locals)?;
    let mut expansion = Expansion::new(body, &mut locals);
    let mut calls = vec![];
    let mut markers = vec![];
    let mut indices = arrays::Indices::default();
    let mut blocks = vec![];
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        let mut statements = Vec::new();
        for (statement_index, s) in data.statements.iter().enumerate() {
            let loc = Location {
                block: bb,
                statement_index,
            };
            statements.push(
                indices
                    .lower(&frame, loc, s, &mut markers, &mut expansion)
                    .map_err(|e| format!("{loc:?}: {e}"))?,
            );
        }
        let t = &data.terminator.kind;
        let terminator = if let Some(step) = panics.lower(bb, t, may_unwind, &mut expansion) {
            step
        } else if let Some(step) = frame.slice_len(t, &mut expansion)? {
            step
        } else if let Some(step) = frame.allocation_call(t, &mut expansion)? {
            step
        } else if let Some(step) = frame.atomic_call(bb, t)? {
            step
        } else if let Some(step) = frame.buffer_call(t, &mut expansion)? {
            step
        } else if let Some(step) = frame.owned_terminator(bb, t, &mut expansion, &mut calls)? {
            step
        } else {
            frame.terminator(t, &mut calls, &mut expansion)?
        };
        let terminator = if may_unwind {
            frame.unwinding(t, terminator, &mut expansion)?
        } else {
            terminator
        };
        blocks.push(Block {
            statements,
            terminator,
        });
    }
    // Keep back edges in the extracted graph. Invariants and termination
    // belong to the verifier, after place and permission resolution.
    frame.visible_places(&mut markers)?;
    frame.derived_loans(&blocks, &mut events);
    blocks.extend(expansion.blocks);
    indices.expand(&mut blocks, &mut markers, &mut events)?;
    let function = ExtractedProcedure {
        name: super::label(tcx, id.to_def_id()),
        operations: Vec::new(),
        body: Graph {
            blocks,
            signature,
            locals,
        },
        contract: Contract {
            correctness: Default::default(),
            requires: vec![],
            ensures: vec![],
        },
        annotations: Annotations {
            loans: events,
            using: vec![],
            proofs: vec![],
        },
    };
    Ok(Body {
        args,
        result,
        function,
        calls,
        markers,
        specialization,
    })
}
