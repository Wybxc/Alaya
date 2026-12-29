//! Compare typed client operations across the two implementations. Project
//! the actual call, operands and control flow without file positions or rustc
//! debug formatting. The source and resource theorems are separate checks.
use cargo_alaya::{Check, path};
use rustc_hir::def_id::{CRATE_DEF_ID, DefId};
use rustc_middle::{
    mir::{
        BinOp, BorrowKind, Operand, Place, ProjectionElem as P, RawPtrKind, Rvalue as R,
        StatementKind as S, TerminatorKind as T, UnwindAction,
    },
    ty::TyCtxt,
};
use serde_json::{Value, json};

fn export(tcx: TyCtxt<'_>, name: &str) -> Check<DefId> {
    tcx.module_children_local(CRATE_DEF_ID)
        .iter()
        .find(|c| c.vis.is_public() && c.ident.name.as_str() == name)
        .and_then(|c| c.res.opt_def_id())
        .filter(|d| d.is_local())
        .ok_or_else(|| format!("missing public {name}"))
}

fn place(p: Place<'_>) -> Check<Value> {
    let mut steps = vec![json!(p.local.index())];
    for proj in p.projection {
        steps.push(match proj {
            P::Deref => json!("deref"),
            P::Field(f, _) => json!(f.index()),
            _ => return Err("unsupported client place".into()),
        });
    }
    Ok(Value::Array(steps))
}

fn operand<'tcx>(tcx: TyCtxt<'tcx>, op: &Operand<'tcx>) -> Check<Value> {
    Ok(match op {
        Operand::Move(p) => json!({"move":place(*p)?}),
        Operand::Copy(p) => json!({"copy":place(*p)?}),
        Operand::Constant(c) if c.const_.ty().is_unit() => json!("unit"),
        Operand::Constant(c) if c.const_.ty() == tcx.types.i32 => json!(
            c.const_
                .try_to_scalar_int()
                .ok_or("expected a literal")?
                .to_i32()
        ),
        _ => return Err("unexpected operand in borrowing client".into()),
    })
}

fn client(tcx: TyCtxt<'_>, name: &str, selector: DefId, expected: usize) -> Check<Value> {
    let body = tcx.optimized_mir(export(tcx, name)?);
    let mut blocks = vec![];
    let (mut calls, mut adds, mut guards, mut tests, mut checked) = (0, 0, 0, 0, 0);
    for block in body.basic_blocks.iter() {
        let mut statements = vec![];
        for stmt in &block.statements {
            let (dest, value) = match &stmt.kind {
                S::Assign(a) => &**a,
                S::StorageLive(_) | S::StorageDead(_) => continue,
                _ => return Err(format!("unsupported effect in {name}")),
            };
            let rhs = match value {
                R::Use(x, _) => operand(tcx, x)?,
                R::Ref(_, BorrowKind::Mut { .. }, p) => json!({"borrow":place(*p)?}),
                R::BinaryOp(op, args) => {
                    let lhs = operand(tcx, &args.0)?;
                    let rhs = operand(tcx, &args.1)?;
                    match op {
                        BinOp::AddWithOverflow if rhs == 1 => {
                            adds += 1;
                            json!({"checkedInc":lhs})
                        }
                        BinOp::Lt => {
                            guards += 1;
                            json!({"lt":[lhs,rhs]})
                        }
                        _ => return Err(format!("unexpected arithmetic in {name}")),
                    }
                }
                _ => return Err(format!("unexpected instruction in {name}")),
            };
            statements.push(json!([place(*dest)?, rhs]));
        }
        let next = match &block.terminator.kind {
            T::Return => json!("return"),
            T::Goto { target, .. } => json!({"goto":target.index()}),
            T::Call {
                func,
                args,
                destination,
                target: Some(target),
                unwind: UnwindAction::Continue,
                ..
            } if func.const_fn_def().is_some_and(|(f, _)| f == selector) && args.len() == 1 => {
                calls += 1;
                json!({"selector":operand(tcx,&args[0].node)?, "into":place(*destination)?, "next":target.index()})
            }
            T::SwitchInt { discr, targets } => {
                tests += 1;
                let cases = targets
                    .iter()
                    .map(|(v, t)| (v, t.index()))
                    .collect::<Vec<_>>();
                json!({"switch":operand(tcx,discr)?,"cases":cases,"else":targets.otherwise().index()})
            }
            T::Assert {
                cond,
                expected: false,
                target,
                unwind: UnwindAction::Continue,
                ..
            } => {
                checked += 1;
                json!({"noOverflow":operand(tcx,cond)?,"next":target.index()})
            }
            _ => return Err(format!("unexpected control flow in {name}")),
        };
        blocks.push(json!([statements, next]));
    }
    let branches = if expected == 1 { 0 } else { expected };
    if calls != 1
        || adds != expected
        || guards != branches
        || tests != branches
        || checked != expected
    {
        return Err(format!(
            "{name} must call the provider once and guard its checked updates"
        ));
    }
    Ok(json!(blocks))
}

pub(super) fn inspect(tcx: TyCtxt<'_>) -> Check<Value> {
    let provider = export(tcx, "larger_mut")?;
    let body = tcx.optimized_mir(provider);
    let mut borrowed = Vec::new();
    let mut raw = Vec::new();
    let mut reborrow = false;
    let mut comparison = None;
    for block in body.basic_blocks.iter() {
        for statement in &block.statements {
            let S::Assign(a) = &statement.kind else {
                continue;
            };
            match &a.1 {
                R::Ref(_, BorrowKind::Mut { .. }, p)
                    if body.local_decls[p.local].ty.is_raw_ptr() =>
                {
                    reborrow = true
                }
                R::Ref(_, BorrowKind::Mut { .. }, p) | R::RawPtr(RawPtrKind::Mut, p) => {
                    if let [P::Deref, P::Field(f, _)] = p.projection[..]
                        && p.local.index() == 1
                    {
                        let fields = if matches!(a.1, R::RawPtr(..)) {
                            &mut raw
                        } else {
                            &mut borrowed
                        };
                        fields.push(f.index());
                    }
                }
                R::BinaryOp(op @ (BinOp::Ge | BinOp::Gt), _) => comparison = Some(*op),
                _ => (),
            }
        }
    }
    raw.sort();
    borrowed.sort();
    let kind = match (&raw[..], &borrowed[..], reborrow, comparison) {
        ([], [0, 1], false, Some(BinOp::Gt)) => "safe",
        ([0, 1], [], true, Some(BinOp::Ge)) => "raw",
        _ => return Err("unexpected provider comparison or field projections".into()),
    };
    Ok(json!({
        "provider":{"kind":kind,"definition":path(tcx,provider)},
        "clients":{"increase":client(tcx,"increase_max",provider,1)?,"scoped":client(tcx,"bump_twice",provider,2)?}
    }))
}
