//! Lower the borrow checker's own MIR, before optimization. Index every
//! statement, including erased bookkeeping. A terminator is at statements.len().
use super::layout::Shape;
use crate::{Check, identity};

use rustc_borrowck::consumers::{
    BodyWithBorrowckFacts, TwoPhaseActivation, calculate_borrows_out_of_scope_at_location,
};
use rustc_hir::{
    def::DefKind,
    def_id::{DefId, LocalDefId},
};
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
        Argument, Arithmetic, Block, Constant, Destination, ExtractedBody as Graph, Indirect,
        LoanArgument, LoanResult, Local, Operand, Place as LocationRef, Root, Statement,
        Terminator, number,
    },
    contract::Contract,
    extraction::DefinitionId,
    linking::ExtractedProcedure,
    types::{Range, bin, scalar},
};

pub(crate) struct Body {
    pub args: Vec<Shape>,
    pub result: Shape,
    pub function: ExtractedProcedure,
    pub calls: Vec<DefId>,
    pub markers: Vec<Marker>,
}

pub(crate) struct Marker {
    pub key: LocalDefId,
    pub block: usize,
    pub index: usize,
    pub bindings: BTreeMap<String, (Address, Shape)>,
    pub visible: Vec<LocationRef>,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Address {
    Slot(usize),
    Deref(usize, usize),
}

impl Address {
    pub fn project(self, n: usize) -> Self {
        match self {
            Self::Slot(i) => Self::Slot(i + n),
            Self::Deref(l, i) => Self::Deref(l, i + n),
        }
    }

    fn destination(self) -> LocationRef {
        match self {
            Self::Slot(i) => LocationRef::Slot(i),
            Self::Deref(l, i) => LocationRef::Indirect(Indirect::Deref(l, i)),
        }
    }

    fn read(self, shape: &Shape) -> Vec<Operand> {
        match self {
            Self::Slot(i) => (i..i + shape.width()).map(Operand::Slot).collect(),
            Self::Deref(local, offset) => (0..shape.width())
                .map(|n| Operand::Deref(local, offset + n))
                .collect(),
        }
    }
}

struct Frame<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a mir::Body<'tcx>,
    offsets: Vec<usize>,
    shapes: Vec<Shape>,
    reservations: HashSet<Location>,
}

impl<'tcx> Frame<'_, 'tcx> {
    fn reference(&self, l: mir::Local) -> bool {
        self.body.local_decls[l].ty.is_ref()
    }

    fn place(&self, p: Place<'tcx>) -> Check<(Address, &Shape)> {
        if self.body.local_decls[p.local].ty.is_raw_ptr() {
            return Err("raw access requires recovering an exclusive loan".into());
        }
        let local = p.local.index();
        let mut shape = &self.shapes[local];
        let mut projections = p.projection.iter();
        let mut address = if self.reference(p.local) {
            if !matches!(projections.next(), Some(ProjectionElem::Deref)) {
                return Err("a reference must be dereferenced or transferred".into());
            }
            Address::Deref(local, 0)
        } else {
            Address::Slot(self.offsets[local])
        };
        for projection in projections {
            let ProjectionElem::Field(field, _) = projection else {
                return Err("unsupported place projection".into());
            };
            let (offset, item) = shape.field(field.index())?;
            address = address.project(offset);
            shape = item;
        }
        Ok((address, shape))
    }

    fn operand(&self, op: &MirOperand<'tcx>) -> Check<Vec<Operand>> {
        match op {
            MirOperand::Copy(p) | MirOperand::Move(p) => {
                let (base, shape) = self.place(*p)?;
                Ok(base.read(shape))
            }
            MirOperand::Constant(c) => {
                let shape = Shape::of(self.tcx, c.const_.ty())?;
                if shape.width() == 0 {
                    return Ok(vec![]);
                }
                if matches!(shape, Shape::Enum(_, 1)) {
                    return Ok(vec![number(0)]);
                }
                let v = c
                    .const_
                    .try_eval_bits(self.tcx, TypingEnv::fully_monomorphized())
                    .ok_or("expected a scalar constant")?;
                Ok(vec![Operand::Int(shape.literal(v)?)])
            }
            _ => Err("unsupported MIR operand".into()),
        }
    }

    fn rhs(&self, r: &R<'tcx>, dest: &Shape) -> Check<Vec<Operand>> {
        let one = |op| scalar(self.operand(op)?);
        let expr = match r {
            R::Use(op, _) => return self.operand(op),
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
            R::Aggregate(kind, ops) => match &**kind {
                AggregateKind::Tuple => {
                    let mut xs = Vec::new();
                    for op in ops {
                        xs.extend(self.operand(op)?);
                    }
                    return Ok(xs);
                }
                AggregateKind::Adt(id, ..)
                    if ops.len() == 1 && matches!(dest, Shape::Newtype(owner,_) if id==owner) =>
                {
                    one(ops.iter().next().unwrap())?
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
                scalar(base.read(shape))?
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
                    (Address::Deref(i, 0), self.shapes[i].clone())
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
                    Address::Deref(p.local.index(), 0),
                    &self.shapes[p.local.index()],
                )
            } else if let Ok(place) = self.place(p) {
                place
            } else {
                continue;
            };
            for offset in 0..ty.width() {
                let addr = start.project(offset);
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
            for &(base, ref ty) in site.bindings.values() {
                for offset in 0..ty.width() {
                    let addr = base.project(offset);
                    let &(_, path) = paths
                        .get(&addr)
                        .ok_or("missing move path at proof marker")?;
                    if !cursor.get().contains(path) {
                        visible.insert(addr);
                    }
                }
            }
            site.visible = visible.into_iter().map(Address::destination).collect();
        }
        Ok(())
    }

    fn storage(&self, local: mir::Local, instruction: fn(Local) -> Statement) -> Statement {
        let index = local.index();
        if self.reference(local) || self.body.local_decls[local].ty.is_raw_ptr() {
            return instruction(Local::Pointer(index));
        }
        let width = self.shapes[index].width();
        if width == 0 {
            // The normalized ABI has no addressable slots for a unit value.
            return Statement::Nop;
        }
        instruction(Local::Slots(self.offsets[index], width))
    }

    fn statement(
        &self,
        loc: Location,
        stmt: &mir::Statement<'tcx>,
        sites: &mut Vec<Marker>,
    ) -> Check<Statement> {
        let S::Assign(pair) = &stmt.kind else {
            return match stmt.kind {
                S::StorageLive(l) => Ok(self.storage(l, Statement::StorageLive)),
                S::StorageDead(l) => Ok(self.storage(l, Statement::StorageDead)),
                S::FakeRead(..) | S::AscribeUserType(..) | S::PlaceMention(_) | S::Nop => {
                    Ok(Statement::Nop)
                }
                _ => Err(format!("unsupported MIR statement {:?}", stmt.kind)),
            };
        };
        let (dest, r) = &**pair;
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
            });
            return Ok(Statement::Marker);
        }
        // Raw pointers are confined to an exclusive, typed projection.
        // No casts, aliases, arithmetic or loads/stores via raw pointers.
        if let R::RawPtr(mir::RawPtrKind::Mut, source) = r {
            let (from, ty) = self.place(*source)?;
            if !matches!(from, Address::Deref(..))
                || !dest.projection.is_empty()
                || !self.body.local_decls[dest.local].ty.is_raw_ptr()
                || ty.width() != 1
            {
                return Err("unsupported raw projection".into());
            }
            return Ok(Statement::Raw(dest.local.index(), from.destination()));
        }
        if let R::Ref(_, mir::BorrowKind::Mut { .. }, source) = r {
            if self.body.local_decls[source.local].ty.is_raw_ptr() {
                if !matches!(source.projection[..], [ProjectionElem::Deref])
                    || !dest.projection.is_empty()
                    || !self.reference(dest.local)
                    || self.reservations.contains(&loc)
                {
                    return Err("invalid raw reborrow".into());
                }
                return Ok(Statement::Recover(source.local.index(), dest.local.index()));
            }
            if !self.reservations.contains(&loc) {
                return Err("untracked mutable borrow".into());
            }
            let (from, ty) = self.place(*source)?;
            if !dest.projection.is_empty() || !self.reference(dest.local) || ty.width() == 0 {
                return Err("expected a nonempty loan in a reference local".into());
            }
            return Ok(Statement::Borrow(
                dest.local.index(),
                from.destination(),
                ty.width(),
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
            Ok(Statement::Arithmetic(base.destination(), op, a, b, checked))
        };
        if let R::UnaryOp(UnOp::Neg, arg) = r {
            return arithmetic(
                Arithmetic::Sub,
                number(0),
                scalar(self.operand(arg)?)?,
                false,
            );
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
                    scalar(self.operand(&args.0)?)?,
                    scalar(self.operand(&args.1)?)?,
                    matches!(op, AddWithOverflow | SubWithOverflow | MulWithOverflow),
                );
            }
        }
        let values = self.rhs(r, shape)?;
        if values.len() != shape.width() {
            return Err("assignment width mismatch".into());
        }
        Ok(Statement::Assign(base.destination(), values))
    }

    fn terminator(&self, t: &T<'tcx>, calls: &mut Vec<DefId>) -> Check<Terminator<DefinitionId>> {
        Ok(match t {
            T::Return => Terminator::Return,
            // A panic or any other diverging call has no normal continuation.
            // Its path must be impossible, even in a function returning unit.
            T::Call { target: None, .. }
            | T::Unreachable
            | T::UnwindResume
            | T::UnwindTerminate { .. } => Terminator::Unreachable,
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
                    scalar(self.operand(cond)?)?,
                    number(u8::from(*expected)),
                );
                Terminator::Assert(test, target.index())
            }
            T::SwitchInt { discr, targets } => {
                let key = scalar(self.operand(discr)?)?;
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
                target: Some(target),
                ..
            } => {
                let (callee, params) = func.const_fn_def().ok_or("indirect Rust call")?;
                if !params.is_empty()
                    || !matches!(self.tcx.def_kind(callee), DefKind::Fn | DefKind::AssocFn)
                {
                    return Err("expected a direct call to a monomorphic function".into());
                }
                let mut operands = Vec::new();
                for arg in args {
                    if let MirOperand::Move(place) = &arg.node
                        && place.projection.is_empty()
                        && self.reference(place.local)
                    {
                        let l = place.local.index();
                        operands.push(Argument::Loan(LoanArgument::Mutable(
                            l,
                            self.shapes[l].width(),
                        )));
                    } else {
                        operands.extend(self.operand(&arg.node)?.into_iter().map(Argument::Scalar));
                    }
                }
                let dest = if self.reference(destination.local) && destination.projection.is_empty()
                {
                    Destination::Loan(LoanResult::Reference(destination.local.index()))
                } else {
                    Destination::Place(self.place(*destination)?.0.destination())
                };
                calls.push(callee);
                Terminator::Call(identity(self.tcx, callee), operands, dest, target.index())
            }
            _ => return Err(format!("unsupported MIR terminator {t:?}")),
        })
    }
}

fn point(l: Location) -> [usize; 2] {
    [l.block.index(), l.statement_index]
}

fn pointee<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>) -> Check<Shape> {
    match ty.kind() {
        ty::Ref(_, inner, mutability) if mutability.is_mut() => Shape::of(tcx, inner),
        _ => Shape::of(tcx, ty),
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
    if tcx
        .fn_sig(id)
        .instantiate_identity()
        .skip_binder()
        .safety()
        .is_unsafe()
    {
        return Err("unsafe functions need a separate refinement".into());
    }
    let shapes = body
        .local_decls
        .iter_enumerated()
        .map(|(local, l)| {
            if let ty::RawPtr(inner, m) = l.ty.kind()
                && m.is_mut()
                && local.index() > body.arg_count
            {
                Shape::of(tcx, inner)
            } else {
                pointee(tcx, l.ty)
            }
        })
        .collect::<Check<Vec<_>>>()?;
    let args = shapes[1..1 + body.arg_count].to_vec();
    let result = shapes[0].clone();
    let (mut inputs, mut outputs, mut locals) = (vec![], vec![], vec![]);
    let mut offsets = vec![0; shapes.len()];
    let mut roots = vec![];
    let mut preserved = vec![];
    for l in body.args_iter() {
        let i = l.index();
        offsets[i] = inputs.len();
        if body.local_decls[l].ty.is_ref() {
            if shapes[i].width() == 0 {
                return Err("zero-sized reference input".into());
            }
            roots.push(Root(i, inputs.len(), shapes[i].width()));
            shapes[i].bounds(&mut preserved);
        }
        shapes[i].bounds(&mut inputs);
    }
    offsets[0] = inputs.len();
    let returns_ref = body.return_ty().is_ref();
    if returns_ref {
        if roots.len() != 1 || result.width() != 1 || preserved.is_empty() {
            return Err("returning a loan requires one input owner and a scalar projection".into());
        }
        let mut selected = Vec::new();
        result.bounds(&mut selected);
        if !preserved.iter().all(|r| r == &selected[0]) {
            return Err("returning a loan from a heterogeneous product".into());
        }
        outputs.push(Range("0".into(), (preserved.len() - 1).to_string()));
    } else {
        result.bounds(&mut outputs);
    }
    outputs.extend(preserved);
    for (l, d) in body.local_decls.iter_enumerated().skip(1 + body.arg_count) {
        offsets[l.index()] = inputs.len() + outputs.len() + locals.len();
        if !d.ty.is_ref() && !d.ty.is_raw_ptr() {
            shapes[l.index()].bounds(&mut locals);
        }
    }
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
            return Err("multiple mutable loans at one MIR point".into());
        }
        events.push(Loan {
            id: idx.index(),
            region: loan.region().index(),
            issued: point(loc),
            activation,
            ends: deaths,
        });
    }
    let frame = Frame {
        tcx,
        body,
        shapes,
        offsets,
        reservations,
    };
    let mut calls = vec![];
    let mut markers = vec![];
    let mut blocks = vec![];
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        let mut statements = Vec::new();
        for (statement_index, s) in data.statements.iter().enumerate() {
            let loc = Location {
                block: bb,
                statement_index,
            };
            statements.push(
                frame
                    .statement(loc, s, &mut markers)
                    .map_err(|e| format!("{loc:?}: {e}"))?,
            );
        }
        let terminator = frame.terminator(&data.terminator.kind, &mut calls)?;
        blocks.push(Block {
            statements,
            terminator,
        });
    }
    // Detect cycles on normal edges, ignoring borrowck-only imaginary
    // edges and cleanup edges whose success conditions become VCs.
    let mut state = vec![0; blocks.len()];
    let mut work = vec![(mir::START_BLOCK, false)];
    while let Some((bb, exit)) = work.pop() {
        let i = bb.index();
        if exit {
            state[i] = 2;
            continue;
        }
        match state[i] {
            1 => return Err("loops are not supported without an invariant".into()),
            2 => continue,
            _ => (),
        }
        state[i] = 1;
        work.push((bb, true));
        let t = &body.basic_blocks[bb].terminator;
        match t.kind {
            T::FalseEdge { real_target, .. } | T::FalseUnwind { real_target, .. } => {
                work.push((real_target, false))
            }
            _ => work.extend(
                t.successors()
                    .filter(|&b| !body.basic_blocks[b].is_cleanup)
                    .map(|b| (b, false)),
            ),
        }
    }
    frame.visible_places(&mut markers)?;
    let function = ExtractedProcedure {
        name: super::label(tcx, id.to_def_id()),
        inputs,
        outputs,
        locals,
        body: Graph {
            blocks,
            roots,
            returns_ref,
        },
        contract: Contract {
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
    })
}
