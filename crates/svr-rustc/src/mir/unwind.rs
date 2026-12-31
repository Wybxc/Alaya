//! Preserve rustc's cleanup edges at explicitly unwind-aware functions.
//! A checked callee can also have a normal-only signature. Lean selects the
//! delivery rule from that signature, without trusting a caller-side guess.
use super::{
    Callee, Check, Constant, Destination, Expansion, Frame, Operand, RegisterResult, Statement, T,
    Terminator, address, mir, rust_type_in,
};

use super::{DefId, MirOperand, Place, RustType, TyCtxt, ty};
use rustc_hir::def::DefKind;
use rustc_middle::mir::visit::{VisitPlacesWith, Visitor};
use std::collections::HashSet;
use svr_ir::types::TypeKind;

/// Number of plain return fields following the exit tag. A cleanup edge
/// supplies zero padding for each field, including in nested records.
pub(super) fn width(t: &RustType) -> Option<usize> {
    match &t.kind {
        TypeKind::Int(_) | TypeKind::Bool => Some(1),
        TypeKind::Array(element, offsets) => width(element)?.checked_mul(offsets.len()),
        TypeKind::Tuple(fields) | TypeKind::Struct(_, fields, false) => fields
            .iter()
            .try_fold(0usize, |n, f| n.checked_add(width(&f.ty)?)),
        _ => None,
    }
}

/// Only compiler-provided panic entry points with no user-defined
/// formatting or payload code can take the modeled cleanup edge.
fn direct_panic(tcx: TyCtxt<'_>, id: DefId) -> bool {
    let Some(core) = tcx.lang_items().panic_fn() else {
        return false;
    };
    id == core
        || (tcx.parent(id) == tcx.parent(core)
            && tcx.opt_item_name(id).is_some_and(|s| {
                matches!(s.as_str(), "panic_default_msg" | "unreachable_default_msg")
            }))
}

/// A string literal is packaged by `core::fmt::Arguments::from_str`
/// immediately before `panic_fmt`. Both items and the single user of
/// the temporary are checked before erasing its formatting-only value.
pub(super) struct PanicSites {
    locals: HashSet<mir::Local>,
    entries: HashSet<mir::BasicBlock>,
}

impl PanicSites {
    pub(super) fn collect<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>) -> Check<Self> {
        let mut locals = HashSet::new();
        let mut entries = HashSet::new();
        let mut formatted = Vec::new();
        for (bb, block) in body.basic_blocks.iter_enumerated() {
            let T::Call {
                func,
                destination,
                args,
                target,
                ..
            } = &block.terminator.kind
            else {
                continue;
            };
            let Some((id, _)) = func.const_fn_def() else {
                continue;
            };
            if target.is_none() && Some(id) == tcx.lang_items().panic_fmt() {
                formatted.push(bb);
                continue;
            }
            if target.is_none() && direct_panic(tcx, id) {
                entries.insert(bb);
                continue;
            }
            let Some(next) = *target else { continue };
            let ty = destination.ty(body, tcx).ty;
            let ty::Adt(def, _) = ty.kind() else { continue };
            if Some(def.did()) != tcx.lang_items().format_arguments()
                || id.krate != def.did().krate
                || tcx.def_kind(id) != DefKind::AssocFn
                || tcx.item_name(id).as_str() != "from_str"
                || !matches!(
                    tcx.def_kind(tcx.parent(id)),
                    DefKind::Impl { of_trait: false }
                )
                || !tcx
                    .try_normalize_erasing_regions(
                        ty::TypingEnv::fully_monomorphized(),
                        tcx.type_of(tcx.parent(id)).instantiate_identity(),
                    )
                    .is_ok_and(|t| matches!(t.kind(), ty::Adt(receiver, _) if receiver == def))
                || !destination.projection.is_empty()
                || destination.local.index() <= body.arg_count
            {
                continue;
            }
            let [s] = &args[..] else { continue };
            if !matches!(s.node, MirOperand::Constant(_))
                || !matches!(s.node.ty(body, tcx).kind(), ty::Ref(_, t, _) if t.is_str())
            {
                continue;
            }
            let T::Call {
                func,
                args,
                target: None,
                ..
            } = &body.basic_blocks[next].terminator.kind
            else {
                continue;
            };
            if func
                .const_fn_def()
                .is_some_and(|(id, _)| Some(id) == tcx.lang_items().panic_fmt())
                && body.basic_blocks.predecessors()[next].as_slice() == [bb]
                && let [arg] = &args[..]
                && matches!(arg.node, MirOperand::Move(p) if p == *destination)
            {
                entries.insert(next);
                locals.insert(destination.local);
            }
        }
        if formatted.into_iter().any(|bb| !entries.contains(&bb)) {
            return Err("dynamic formatting on unwind paths is unsupported".into());
        }
        if !locals.is_empty() {
            let mut counts = vec![0usize; body.local_decls.len()];
            VisitPlacesWith(|p: Place<'tcx>, c: mir::visit::PlaceContext| {
                if c.is_use() {
                    counts[p.local.index()] += 1;
                }
            })
            .visit_body(body);
            if locals.iter().any(|l| counts[l.index()] != 2) {
                return Err("a panic formatting argument cannot escape its call".into());
            }
        }
        Ok(Self { locals, entries })
    }

    pub(super) fn local(&self, l: mir::Local) -> bool {
        self.locals.contains(&l)
    }

    pub(super) fn lower(
        &self,
        bb: mir::BasicBlock,
        t: &T<'_>,
        enabled: bool,
        extra: &mut Expansion<'_>,
    ) -> Option<Terminator<Callee>> {
        let T::Call {
            destination,
            target,
            unwind,
            ..
        } = t
        else {
            return None;
        };
        if let Some(normal) = target
            && self.local(destination.local)
        {
            return Some(Terminator::Goto(normal.index()));
        }
        self.entries.contains(&bb).then(|| {
            if enabled {
                Terminator::Goto(extra.cleanup(*unwind))
            } else {
                Terminator::Unreachable
            }
        })
    }
}

impl Expansion<'_> {
    fn cleanup(&mut self, action: mir::UnwindAction) -> usize {
        match action {
            mir::UnwindAction::Cleanup(block) => block.index(),
            mir::UnwindAction::Continue => self.append(Vec::new(), Terminator::Resume),
            mir::UnwindAction::Terminate(_) | mir::UnwindAction::Unreachable => {
                self.append(Vec::new(), Terminator::Unreachable)
            }
        }
    }
}

impl<'tcx> Frame<'_, 'tcx> {
    pub(super) fn unwinding(
        &self,
        t: &T<'tcx>,
        term: Terminator<Callee>,
        extra: &mut Expansion<'_>,
    ) -> Check<Terminator<Callee>> {
        let T::Call {
            destination,
            unwind,
            ..
        } = t
        else {
            return Ok(if matches!(t, T::UnwindResume) {
                Terminator::Resume
            } else {
                term
            });
        };
        let ty = destination.ty(self.body, self.tcx).ty;
        let Ok(result) = rust_type_in(self.tcx, self.env, ty) else {
            return Ok(term);
        };
        let Some(fields) = width(&result) else {
            return Ok(term);
        };
        let Terminator::Call(callee, args, Destination::Place(dest), normal) = term else {
            return Ok(term);
        };
        let flag = extra.scratch(rust_type_in(self.tcx, self.env, self.tcx.types.bool)?);
        // Keep the private tagged observation contiguous. In particular,
        // a panic cannot initialize or overwrite the MIR destination.
        let delivered = if fields == 0 {
            normal
        } else {
            let value = extra.scratch(result);
            extra.append(
                vec![Statement::Assign(
                    dest.clone(),
                    vec![Operand::Read(address(value, false))],
                )],
                Terminator::Goto(normal),
            )
        };
        let cleanup = extra.cleanup(*unwind);
        let dispatch = extra.append(
            Vec::new(),
            Terminator::Switch(
                Operand::Read(address(flag, false)),
                vec![(Constant::Int("0".into()), delivered)],
                cleanup,
            ),
        );
        let outcome = RegisterResult::Outcome(dest, flag, dispatch, cleanup);
        Ok(Terminator::Call(
            callee,
            args,
            Destination::Register(outcome),
            normal,
        ))
    }
}
