//! Close a function pointer over a public slot. The only accepted sources
//! are parameters, reified monomorphic Rust items and copies of them.
//! One definition per local makes the origin independent of control flow.
//! rustc checks definite initialization. The verifier sees all call sites.
use super::*;
use rustc_hir::def::DefKind;
use rustc_middle::ty::{TypeVisitableExt, adjustment::PointerCoercion};

#[derive(Clone, Copy)]
enum Source {
    Input(usize),
    Item(DefId),
    Copy(mir::Local),
}

pub(super) struct Operations {
    sources: BTreeMap<mir::Local, Source>,
}

fn local(op: &MirOperand<'_>) -> Check<mir::Local> {
    match op {
        MirOperand::Move(p) | MirOperand::Copy(p) if p.projection.is_empty() => Ok(p.local),
        _ => Err("expected a function pointer local".into()),
    }
}

impl Operations {
    pub(super) fn check(body: &mir::Body<'_>) -> Check<Self> {
        let mut sources = BTreeMap::new();
        for l in body.args_iter() {
            if body.local_decls[l].ty.is_fn_ptr() {
                sources.insert(l, Source::Input(l.index() - 1));
            }
        }
        for data in body.basic_blocks.iter() {
            for stmt in &data.statements {
                let S::Assign(pair) = &stmt.kind else {
                    continue;
                };
                let (dest, r) = &**pair;
                if !body.local_decls[dest.local].ty.is_fn_ptr() {
                    continue;
                }
                if !dest.projection.is_empty() || dest.local.index() == 0 {
                    return Err("function pointers cannot escape the call environment".into());
                }
                let source = match r {
                    R::Use(op, _) => Source::Copy(local(op)?),
                    R::Cast(
                        mir::CastKind::PointerCoercion(
                            PointerCoercion::ReifyFnPointer(rustc_hir::Safety::Safe),
                            _,
                        ),
                        op,
                        _,
                    ) => {
                        let (item, params) = op
                            .const_fn_def()
                            .ok_or("expected a reified function item")?;
                        if !params.is_empty() {
                            return Err("expected a monomorphic callback".into());
                        }
                        Source::Item(item)
                    }
                    _ => return Err("unsupported function pointer conversion".into()),
                };
                if sources.insert(dest.local, source).is_some() {
                    return Err("a function pointer must have a unique definition".into());
                }
            }
        }
        Ok(Self { sources })
    }

    fn origin(&self, op: &MirOperand<'_>) -> Check<Source> {
        let mut l = local(op)?;
        for _ in 0..self.sources.len() {
            match self.sources.get(&l).copied() {
                Some(Source::Copy(from)) => l = from,
                Some(x) => return Ok(x),
                None => break,
            }
        }
        Err("a call needs a single statically resolved function pointer origin".into())
    }

    pub(super) fn bind<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        f: &MirOperand<'tcx>,
        operands: Vec<(usize, &MirOperand<'tcx>)>,
        calls: &mut Vec<DefId>,
    ) -> Check<Callee> {
        let mut bindings = Vec::with_capacity(operands.len());
        let mut specialization = Vec::new();
        let item = if let Some((callee, params)) = f.const_fn_def() {
            if !params.is_empty()
                && operands.is_empty()
                && params.iter().all(|a| {
                    a.as_type().is_some_and(|t| {
                        !t.has_non_region_param() && !matches!(t.kind(), ty::Closure(..))
                    })
                })
                && matches!(tcx.def_kind(callee), DefKind::Fn | DefKind::AssocFn)
                && tcx
                    .fn_sig(callee)
                    .instantiate_identity()
                    .skip_binder()
                    .inputs_and_output
                    .iter()
                    .any(|t| crate::layout::boxed(tcx, t.peel_refs()).is_some())
            {
                let types = params
                    .types()
                    .map(|t| crate::layout::nominal(tcx, t))
                    .collect::<Check<_>>()?;
                calls.push(callee);
                return Ok(Callee::Instance {
                    function: identity(tcx, callee),
                    types,
                });
            }
            for (i, arg) in params.iter().enumerate() {
                match arg.as_type().map(|t| t.kind()) {
                    Some(ty::Param(p)) if p.index as usize == i => {}
                    Some(ty::Uint(_) | ty::Int(_) | ty::Bool) => {
                        specialization.push(specialize::argument(
                            tcx,
                            callee,
                            i,
                            params.type_at(i),
                        )?);
                    }
                    Some(ty::Closure(def, args))
                        if args.as_closure().kind() == ty::ClosureKind::FnMut =>
                    {
                        let sig = tcx.fn_sig(callee).instantiate_identity().skip_binder();
                        let mut slots = sig.inputs().iter().enumerate().filter_map(|(index, t)| {
                            (crate::spec::contract::receiver(*t) == Some(i as u32)).then_some(index)
                        });
                        let index = slots.next().ok_or("missing FnMut argument")?;
                        if slots.next().is_some() {
                            return Err("ambiguous FnMut argument".into());
                        }
                        calls.push(def);
                        bindings.push((index, identity(tcx, def)));
                    }
                    _ => {
                        return Err(
                            "a generic call must preserve the type parameters in order".into()
                        );
                    }
                }
            }
            callee
        } else {
            match self.origin(f)? {
                Source::Item(id) => id,
                Source::Input(parameter) if operands.is_empty() => {
                    return Ok(Callee::Formal { parameter });
                }
                _ => return Err("unsupported higher-order operation operand".into()),
            }
        };
        if !matches!(tcx.def_kind(item), DefKind::Fn | DefKind::AssocFn) {
            return Err("expected a Rust function or associated function".into());
        }
        calls.push(item);
        let function = identity(tcx, item);
        if !specialization.is_empty() && bindings.is_empty() {
            return Err("scalar type arguments require a checked operation signature".into());
        }
        if operands.is_empty() && bindings.is_empty() {
            return Ok(Callee::Direct(function));
        }
        for (i, op) in operands {
            let Source::Item(id) = self.origin(op)? else {
                return Err(
                    "a function pointer argument needs a concrete Rust function item".into(),
                );
            };
            calls.push(id);
            bindings.push((i, identity(tcx, id)));
        }
        bindings.sort_by_key(|&(i, _)| i);
        Ok(Callee::Apply {
            function,
            bindings,
            specialization,
        })
    }
}
