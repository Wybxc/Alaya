//! rustc can omit a loan when copying or projecting a shared reference.
//! Keep that register as a child of its shared source. Backward liveness
//! suggests end points, including the uses of further copies. Verification
//! replays each release and every dereference independently.
use super::{Block, Frame, Loan, Location, Statement, mir, point, ty};
use rustc_mir_dataflow::{Analysis, impls::MaybeLiveLocals};
use std::collections::BTreeSet;

impl Frame<'_, '_> {
    pub(super) fn shared(&self, l: mir::Local) -> bool {
        matches!(self.body.local_decls[l].ty.kind(), ty::Ref(_, _, m) if !m.is_mut())
    }

    pub(super) fn derived_loans<C>(&self, blocks: &[Block<C>], events: &mut Vec<Loan>) {
        let mut copies = Vec::new();
        for (b, block) in blocks.iter().enumerate() {
            for (statement_index, statement) in block.statements.iter().enumerate() {
                let Statement::Borrow(dst, src) = statement else {
                    continue;
                };
                let location = Location {
                    block: mir::BasicBlock::from_usize(b),
                    statement_index,
                };
                if !self.reservations.contains(&location) {
                    copies.push((location, *dst, src.local));
                }
            }
        }
        if copies.is_empty() {
            return;
        }
        let mut live = MaybeLiveLocals
            .iterate_to_fixpoint(self.tcx, self.body, None)
            .into_results_cursor(self.body);
        for &(start, local, _) in &copies {
            let mut aliases = BTreeSet::from([local]);
            loop {
                let count = aliases.len();
                for &(_, child, parent) in &copies {
                    if aliases.contains(&parent) {
                        aliases.insert(child);
                    }
                }
                if aliases.len() == count {
                    break;
                }
            }
            let mut ends = BTreeSet::new();
            for (block, data) in mir::traversal::preorder(self.body) {
                // The backward transfer for a statement produces its live-in
                // set. Seek in reverse order to avoid replaying the block.
                let mut next_live = false;
                for statement_index in (0..=data.statements.len()).rev() {
                    let here = Location {
                        block,
                        statement_index,
                    };
                    live.seek_after_primary_effect(here);
                    let in_use = aliases
                        .iter()
                        .any(|i| live.get().contains(mir::Local::from_usize(*i)));
                    if statement_index == data.statements.len() {
                        if in_use {
                            for successor in data.terminator.successors() {
                                let edge = Location {
                                    block: successor,
                                    statement_index: 0,
                                };
                                live.seek_after_primary_effect(edge);
                                if !aliases
                                    .iter()
                                    .any(|i| live.get().contains(mir::Local::from_usize(*i)))
                                {
                                    ends.insert(point(edge));
                                }
                            }
                        }
                    } else if (in_use || here == start) && !next_live {
                        ends.insert([block.index(), statement_index + 1]);
                    }
                    next_live = in_use;
                }
            }
            events.push(Loan {
                id: events.len(),
                region: None,
                issued: point(start),
                activation: None,
                ends: ends.into_iter().collect(),
            });
        }
    }
}
