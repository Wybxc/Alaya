//! Lower scalar Layout::array and the global allocator. A layout local
//! holds its captured count, with stride and alignment fixed by rustc.
//! Result::unwrap checks the array limit before exposing that count.
use super::{
    Callee, Check, Expansion, Frame, MirOperand, Operand, Place, R, S, Statement, T, Terminator,
    TyCtxt, TypingEnv, mir, number, rust_type_in, ty,
};
use rustc_hir::def::DefKind;
use rustc_span::sym;
use std::collections::HashMap;
use svr_ir::types::{RustType, TypeKind};

#[derive(PartialEq, Eq)]
enum Operation {
    Array,
    Unwrap,
    Allocate,
    Deallocate,
}

fn operation<'tcx>(tcx: TyCtxt<'tcx>, func: &MirOperand<'tcx>) -> Option<Operation> {
    let (id, _) = func.const_fn_def()?;
    let owner = tcx.parent(id);
    match tcx.def_kind(id) {
        DefKind::AssocFn if matches!(tcx.def_kind(owner), DefKind::Impl { of_trait: false }) => {
            let ty::Adt(def, _) = tcx
                .type_of(owner)
                .instantiate_identity()
                .skip_norm_wip()
                .kind()
            else {
                return None;
            };
            if Some(def.did()) == tcx.lang_items().alloc_layout()
                && tcx.item_name(id).as_str() == "array"
            {
                return Some(Operation::Array);
            }
            if tcx.is_diagnostic_item(sym::Result, def.did()) && tcx.item_name(id) == sym::unwrap {
                return Some(Operation::Unwrap);
            }
            None
        }
        // Check crate identity as well as the module. An unrelated
        // function with the same spelling is an ordinary import.
        DefKind::Fn
            if id.krate == tcx.lang_items().owned_box()?.krate
                && tcx.def_kind(owner) == DefKind::Mod
                && tcx.item_name(owner) == sym::alloc =>
        {
            match tcx.item_name(id) {
                sym::alloc => Some(Operation::Allocate),
                sym::dealloc => Some(Operation::Deallocate),
                _ => None,
            }
        }
        _ => None,
    }
}

#[derive(Clone, PartialEq, Eq)]
struct Layout {
    element: RustType,
    checked: bool,
}

#[derive(Default)]
pub(super) struct Layouts(HashMap<mir::Local, Layout>);

impl Layouts {
    pub fn contains(&self, local: mir::Local) -> bool {
        self.0.contains_key(&local)
    }

    fn record(&mut self, dest: Place<'_>, args: usize, layout: Layout) -> Check<()> {
        if dest.local.index() <= args || !dest.projection.is_empty() {
            return Err("an array layout must stay in a local temporary".into());
        }
        if self
            .0
            .insert(dest.local, layout.clone())
            .is_some_and(|old| old != layout)
        {
            return Err("conflicting element layouts in one temporary".into());
        }
        Ok(())
    }

    fn from_operand(&self, op: &MirOperand<'_>) -> Option<&Layout> {
        let p = op.place()?;
        if !p.projection.is_empty() {
            return None;
        }
        self.0.get(&p.local)
    }

    pub fn collect<'tcx>(
        tcx: TyCtxt<'tcx>,
        env: TypingEnv<'tcx>,
        body: &mir::Body<'tcx>,
    ) -> Check<Self> {
        let mut layouts = Self::default();
        for block in body.basic_blocks.iter() {
            if let T::Call {
                func, destination, ..
            } = &block.terminator.kind
                && operation(tcx, func) == Some(Operation::Array)
            {
                let (_, generics) = func.const_fn_def().ok_or("expected Layout::array")?;
                let ty = generics.types().last().ok_or("missing array element")?;
                let element = rust_type_in(tcx, env, ty)?;
                if !matches!(element.kind, TypeKind::Int(_) | TypeKind::Bool)
                    || element.layout.size == 0
                {
                    return Err("array allocation requires plain scalar elements".into());
                }
                layouts.record(
                    *destination,
                    body.arg_count,
                    Layout {
                        element,
                        checked: false,
                    },
                )?;
            }
        }
        if layouts.0.is_empty() {
            return Ok(layouts);
        }
        loop {
            let previous = layouts.0.len();
            for block in body.basic_blocks.iter() {
                for statement in &block.statements {
                    if let S::Assign(pair) = &statement.kind
                        && let R::Use(op, _) = &pair.1
                        && let Some(layout) = layouts.from_operand(op).cloned()
                    {
                        layouts.record(pair.0, body.arg_count, layout)?;
                    }
                }
                if let T::Call {
                    func,
                    args,
                    destination,
                    ..
                } = &block.terminator.kind
                    && operation(tcx, func) == Some(Operation::Unwrap)
                    && let [arg] = &args[..]
                    && let Some(mut layout) = layouts.from_operand(&arg.node).cloned()
                {
                    layout.checked = true;
                    layouts.record(*destination, body.arg_count, layout)?;
                }
            }
            if layouts.0.len() == previous {
                break;
            }
        }
        Ok(layouts)
    }
}

impl<'tcx> Frame<'_, 'tcx> {
    pub(super) fn allocation_call(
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
        let Some(op) = operation(self.tcx, func) else {
            return Ok(None);
        };
        let next = target.index();
        let checked = |p: &MirOperand<'tcx>| -> Check<_> {
            let layout = self
                .layouts
                .from_operand(p)
                .filter(|l| l.checked)
                .ok_or("expected a checked array layout")?;
            Ok(layout.element.clone())
        };
        let term = match (op, &args[..]) {
            (Operation::Array, [n]) => {
                let save =
                    Statement::Assign(self.place(*destination)?.0, vec![self.operand(&n.node)?]);
                Terminator::Goto(extra.append(vec![save], Terminator::Goto(next)))
            }
            (Operation::Unwrap, [r]) => {
                let Some(layout) = self.layouts.from_operand(&r.node) else {
                    return Ok(None);
                };
                let dest = self.place(*destination)?.0;
                let limit = i64::MAX as u64 / layout.element.layout.size;
                let guard = Operand::Le(
                    Box::new(Operand::Read(dest.clone())),
                    Box::new(number(limit)),
                );
                let save = Statement::Assign(dest, vec![self.operand(&r.node)?]);
                Terminator::Goto(extra.append(vec![save], Terminator::Assert(guard, next)))
            }
            (Operation::Allocate, [l]) => Terminator::AllocArray(
                checked(&l.node)?,
                self.operand(&l.node)?,
                self.place(*destination)?.0,
                next,
            ),
            (Operation::Deallocate, [p, l]) => {
                let src = p.node.place().ok_or("expected the allocation base")?;
                Terminator::FreeArray(
                    checked(&l.node)?,
                    self.place(src)?.0,
                    self.operand(&l.node)?,
                    next,
                )
            }
            _ => return Err("invalid allocator signature".into()),
        };
        Ok(Some(term))
    }
}
