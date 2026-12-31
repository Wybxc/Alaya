//! A runtime index into a fixed array selects a field of a finite product.
//! Split at the indexed statement and use ordinary typed operations on each
//! arm. Preserve the original loan and proof points through this expansion.
use super::{
    Block, Callee, Check, Constant, Frame, Loan, Location, Marker, Operand, Place, ProjectionElem,
    S, Shape, Statement, Terminator, TyCtxt, address, mir, point,
};
use rustc_middle::mir::visit::{MutVisitor, PlaceContext, VisitPlacesWith, Visitor};
use std::collections::BTreeMap;
use svr_ir::cfg::Point;

struct Select<'tcx> {
    tcx: TyCtxt<'tcx>,
    choices: Vec<(Place<'tcx>, usize)>,
    offset: usize,
}

impl<'tcx> MutVisitor<'tcx> for Select<'tcx> {
    fn tcx(&self) -> TyCtxt<'tcx> {
        self.tcx
    }
    fn visit_place(&mut self, p: &mut Place<'tcx>, _: PlaceContext, _: Location) {
        if let Some((_, len)) = self.choices.iter().find(|(q, _)| q == p) {
            let (base, _) = p.as_ref().last_projection().unwrap();
            *p = base.project_deeper(
                &[ProjectionElem::ConstantIndex {
                    offset: self.offset as u64,
                    min_length: *len as u64,
                    from_end: false,
                }],
                self.tcx,
            );
        }
    }
}

#[derive(Default)]
pub(super) struct Indices {
    sites: BTreeMap<Point, (usize, Vec<Statement>)>,
}

impl Indices {
    pub(super) fn lower<'tcx>(
        &mut self,
        frame: &Frame<'_, 'tcx>,
        loc: Location,
        stmt: &mir::Statement<'tcx>,
        markers: &mut Vec<Marker>,
        extra: &mut super::Expansion<'_>,
    ) -> Check<Statement> {
        // Even [value; 0] evaluates its operand. A zero-width destination
        // has no fields to initialize, but reading the value must still
        // pass the same permission and initialization checks.
        if let S::Assign(pair) = &stmt.kind
            && let (dest, super::R::Repeat(value, count)) = &**pair
            && count.try_to_target_usize(frame.tcx) == Some(0)
            && let (_, Shape::Array(fields)) = frame.place(*dest)?
            && fields.is_empty()
        {
            let t = value.ty(frame.body, frame.tcx);
            let temp = extra.scratch(super::rust_type_in(frame.tcx, frame.env, t)?);
            return Ok(Statement::Assign(
                address(temp, false),
                vec![frame.operand(value)?],
            ));
        }
        if !matches!(stmt.kind, S::Assign(_)) {
            return frame.statement(loc, stmt, markers);
        }
        let mut selected = Select {
            tcx: frame.tcx,
            choices: Vec::new(),
            offset: 0,
        };
        let mut indexes = Vec::new();
        VisitPlacesWith(|p: Place<'tcx>, _: PlaceContext| {
            if let Some((base, ProjectionElem::Index(index))) = p.as_ref().last_projection()
                && let Ok((_, Shape::Array(fields))) = frame.place(base.to_place(frame.tcx))
            {
                selected.choices.push((p, fields.len()));
                indexes.push(index);
            }
        })
        .visit_statement(stmt, loc);
        let Some(&index) = indexes.first() else {
            return frame.statement(loc, stmt, markers);
        };
        if indexes.iter().any(|i| *i != index) {
            return Err("use separate statements for independent array indexes".into());
        }
        let count = selected.choices.iter().map(|(_, n)| *n).min().unwrap();
        let mut cases = Vec::new();
        for offset in 0..count {
            let mut fixed = stmt.clone();
            selected.offset = offset;
            selected.visit_statement(&mut fixed, loc);
            let step = frame.statement(loc, &fixed, &mut Vec::new())?;
            if matches!(step, Statement::Marker) {
                return Err("proof markers cannot select an indexed destination".into());
            }
            cases.push(step);
        }
        // Until liveness is computed every occurrence still has its MIR
        // position. Each arm borrows from the same root through the same
        // destination register, if the statement is a borrow at all.
        let original = cases.first().cloned().unwrap_or(Statement::Nop);
        self.sites.insert(point(loc), (index.index(), cases));
        Ok(original)
    }

    pub(super) fn expand(
        self,
        blocks: &mut Vec<Block<Callee>>,
        markers: &mut [Marker],
        loans: &mut Vec<Loan>,
    ) -> Check<()> {
        if self.sites.is_empty() {
            return Ok(());
        }
        let fault = blocks.len();
        blocks.push(Block {
            statements: vec![],
            terminator: Terminator::Unreachable,
        });
        let mut moved = BTreeMap::new();
        let mut issues = BTreeMap::new();
        // Work from the end of each block so every pending split retains
        // its original statement index. The suffix includes the terminator.
        for ([b, i], (index, arms)) in self.sites.into_iter().rev() {
            let next = blocks.len();
            let suffix = blocks[b].statements.split_off(i + 1);
            blocks[b].statements.pop();
            for j in 0..=suffix.len() {
                moved.insert([b, i + 1 + j], [next, j]);
            }
            let mut table = Vec::new();
            let mut branches = Vec::new();
            for (k, stmt) in arms.into_iter().enumerate() {
                table.push((Constant::Int(k.to_string()), next + 1 + k));
                if matches!(stmt, Statement::Borrow(..)) {
                    branches.push([next + 1 + k, 0]);
                }
                blocks.push(Block {
                    statements: vec![stmt],
                    terminator: Terminator::Goto(next),
                });
            }
            if !branches.is_empty() {
                issues.insert([b, i], branches);
            }
            let dispatch = Terminator::Switch(Operand::Read(address(index, false)), table, fault);
            let terminator = std::mem::replace(&mut blocks[b].terminator, dispatch);
            blocks.insert(
                next,
                Block {
                    statements: suffix,
                    terminator,
                },
            );
        }
        let remap = |p: Point| moved.get(&p).copied().unwrap_or(p);
        for marker in markers {
            [marker.block, marker.index] = remap([marker.block, marker.index]);
        }
        let mut more = Vec::new();
        let first = loans.len();
        for loan in loans.iter_mut() {
            loan.activation = loan.activation.map(remap);
            loan.ends.iter_mut().for_each(|p| *p = remap(*p));
            if let Some(arms) = issues.get(&loan.issued) {
                if loan.activation.is_some() && arms.len() > 1 {
                    return Err("two-phase indexed reservations need a unique activation".into());
                }
                // The arms are mutually exclusive. Each has its own
                // reservation, retaining the same region and deadlines.
                loan.issued = arms[0];
                for &issued in &arms[1..] {
                    more.push(Loan {
                        id: first + more.len(),
                        issued,
                        ..loan.clone()
                    });
                }
            } else {
                loan.issued = remap(loan.issued);
            }
        }
        loans.extend(more);
        Ok(())
    }
}
