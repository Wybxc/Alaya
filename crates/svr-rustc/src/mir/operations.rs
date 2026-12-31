//! Close a function pointer over a public slot. The only accepted sources
//! are parameters, reified monomorphic Rust items and copies of them.
//! One definition per local makes the origin independent of control flow.
//! rustc checks definite initialization. The verifier sees all call sites.
use super::*;
use rustc_middle::ty::adjustment::PointerCoercion;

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
        let item = if let Some((callee, params)) = f.const_fn_def() {
            if !params.iter().enumerate().all(|(i, a)| {
                a.as_type()
                    .is_some_and(|t| matches!(t.kind(),ty::Param(p) if p.index as usize == i))
            }) {
                return Err("a generic call must preserve the type parameters in order".into());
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
        if operands.is_empty() {
            return Ok(Callee::Direct(function));
        }
        let mut bindings = Vec::with_capacity(operands.len());
        for (i, op) in operands {
            let Source::Item(id) = self.origin(op)? else {
                return Err(
                    "a function pointer argument needs a concrete Rust function item".into(),
                );
            };
            calls.push(id);
            bindings.push((i, identity(tcx, id)));
        }
        Ok(Callee::Apply { function, bindings })
    }
}
