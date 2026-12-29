//! Project the typed HIR of the two by-value visitors into the syntax
//! interpreted and independently rendered by Lean.
use super::local;
use cargo_alaya::{Check, path};
use rustc_ast::LitKind;
use rustc_hir::{
    Arm, BinOpKind, BindingMode, Expr, ExprKind as E, HirId, Pat, PatExprKind, PatKind as P,
    StmtKind, UnOp,
    def::{CtorOf, DefKind, Res},
    def_id::DefId,
};
use rustc_middle::ty::{self, TyCtxt, TypeckResults};
use rustc_span::sym;
use serde_json::{Value, json};

struct Visitor<'tcx> {
    tcx: TyCtxt<'tcx>,
    types: &'tcx TypeckResults<'tcx>,
    entry: DefId,
    tree: DefId,
    input: HirId,
}

#[derive(Clone, Copy)]
struct Locals {
    left: HirId,
    right: HirId,
}

fn binding(p: &Pat<'_>) -> Check<HirId> {
    match p.kind {
        P::Binding(BindingMode::NONE, id, _, None) => Ok(id),
        _ => Err("expected a by-value binding".into()),
    }
}

impl<'tcx> Visitor<'tcx> {
    fn resolve(&self, e: &Expr<'tcx>) -> Check<Res> {
        match e.kind {
            E::Path(ref q) => Ok(self.types.qpath_res(q, e.hir_id)),
            _ => Err("expected a resolved path".into()),
        }
    }

    fn constructor(&self, res: Res) -> Check<String> {
        let Res::Def(DefKind::Ctor(CtorOf::Variant, _), ctor) = res else {
            return Err("expected an enum constructor".into());
        };
        let variant = self.tcx.parent(ctor);
        if self.tcx.parent(variant) != self.tree {
            return Err("constructor belongs to a different enum".into());
        }
        Ok(self.tcx.item_name(variant).to_string())
    }

    fn pattern(&self, p: &Pat<'tcx>, expect: &str) -> Check<&'tcx [Pat<'tcx>]> {
        if let P::TupleStruct(ref q, fields, _) = p.kind
            && self.constructor(self.types.qpath_res(q, p.hir_id))? == expect
        {
            return Ok(fields);
        }
        Err(format!("expected a {expect} pattern"))
    }

    fn branch(&self, p: &Pat<'tcx>, tag: &str) -> Check<Locals> {
        let [a, b] = self.pattern(p, tag)? else {
            return Err("expected two operands".into());
        };
        Ok(Locals {
            left: binding(a)?,
            right: binding(b)?,
        })
    }

    fn atoms(&self, p: &Pat<'tcx>) -> Check<()> {
        if let P::Or([c, v]) = p.kind
            && let [x] = self.pattern(c, "Const")?
            && matches!(x.kind, P::Wild)
            && let [y] = self.pattern(v, "Var")?
            && matches!(y.kind, P::Wild)
        {
            return Ok(());
        }
        Err("expected the two atomic variants".into())
    }

    fn place(&self, env: Locals, e: &Expr<'tcx>) -> Check<Value> {
        let (kind, operand) = match e.kind {
            E::Unary(UnOp::Deref, inner) if self.types.expr_ty(inner).is_box_global(self.tcx) => {
                ("unbox", inner)
            }
            _ => ("local", e),
        };
        let Res::Local(id) = self.resolve(operand)? else {
            return Err("expected a local".into());
        };
        let slot = if id == self.input {
            "arg"
        } else if id == env.left {
            "lhs"
        } else if id == env.right {
            "rhs"
        } else {
            return Err("stale or unknown binding".into());
        };
        Ok(json!({(kind):{"x":slot}}))
    }

    fn boxed(&self, e: &Expr<'tcx>) -> Check<&'tcx Expr<'tcx>> {
        if let E::Call(f, [v]) = e.kind
            && let Some(id) = self.resolve(f)?.opt_def_id()
            && self.tcx.is_diagnostic_item(sym::box_new, id)
            && self.types.expr_ty(e).is_box_global(self.tcx)
        {
            return Ok(v);
        }
        Err("expected Box::new".into())
    }

    fn node(
        &self,
        e: &Expr<'tcx>,
        mut arg: impl FnMut(&'tcx Expr<'tcx>) -> Check<Value>,
    ) -> Check<Value> {
        let E::Call(f, [left, right]) = e.kind else {
            return Err("expected a binary constructor".into());
        };
        let op = match self.constructor(self.resolve(f)?)?.as_str() {
            "Add" => "add",
            "Mul" => "mul",
            _ => return Err("unsupported tree operation".into()),
        };
        Ok(json!({"op":op,"left":arg(self.boxed(left)?)?, "right":arg(self.boxed(right)?)?}))
    }

    fn value(&self, env: Locals, e: &Expr<'tcx>) -> Check<Value> {
        if let E::Call(f, [arg]) = e.kind {
            let callee = self.resolve(f)?;
            if callee.opt_def_id() == Some(self.entry) {
                return Ok(json!({"call":{"p":self.place(env,arg)?}}));
            }
            if self.constructor(callee)? == "Const"
                && let E::Lit(lit) = arg.kind
                && matches!(lit.node,LitKind::Int(v,_) if v.get()==0)
            {
                return Ok(json!("zero"));
            }
            return Err("unsupported visitor call".into());
        }
        Ok(json!({"move":{"p":self.place(env,e)?}}))
    }

    fn simplify(&self, env: Locals, e: &Expr<'tcx>) -> Check<Value> {
        match e.kind {
            E::Block(block, None) => {
                let tail = block.expr.ok_or("missing block result")?;
                let [stmt] = block.stmts else {
                    return Err("expected a single move binding".into());
                };
                let StmtKind::Let(b) = stmt.kind else {
                    return Err("unsupported side effect".into());
                };
                if b.els.is_some() {
                    return Err("unexpected let-else".into());
                }
                let v = self.value(env, b.init.ok_or("missing initializer")?)?;
                let inner = Locals {
                    left: binding(b.pat)?,
                    ..env
                };
                Ok(json!({"bind":{"name":"lhs","rhs":v,"rest":self.simplify(inner,tail)?}}))
            }
            E::Match(scrutinee, [zero, other], _)
                if zero.guard.is_none() && other.guard.is_none() =>
            {
                let [p] = self.pattern(zero.pat, "Const")? else {
                    return Err("expected a constant".into());
                };
                if !matches!(p.kind,P::Expr(expr) if matches!(expr.kind,
                    PatExprKind::Lit{lit,negated:false} if matches!(lit.node,LitKind::Int(n,_) if n.get()==0)))
                {
                    return Err("expected a zero test".into());
                }
                let inner = Locals {
                    right: binding(other.pat)?,
                    ..env
                };
                Ok(json!({"matchZero":{"v":self.value(env,scrutinee)?,
                    "yes":self.simplify(env,zero.body)?, "name":"rhs", "other":self.simplify(inner,other.body)?}}))
            }
            E::Call(_, [_, _]) => Ok(json!({"node":self.node(e,|x|self.value(env,x))?})),
            _ => Ok(json!({"ret":{"v":self.value(env,e)?}})),
        }
    }

    fn leaf(&self, e: &Expr<'tcx>, replacement: HirId) -> Check<Value> {
        if let E::MethodCall(_, receiver, [], _) = e.kind
            && self.types.type_dependent_def_id(e.hir_id) == self.tcx.lang_items().clone_fn()
            && self.resolve(receiver)? == Res::Local(replacement)
        {
            return Ok(json!("copy"));
        }
        if self.resolve(e)? == Res::Local(self.input) {
            return Ok(json!("input"));
        }
        Err("unexpected substitution leaf".into())
    }

    fn substitution(&self, arms: &[Arm<'tcx>], slot: HirId, replacement: HirId) -> Check<Value> {
        let [hit, miss, add, mul] = arms else {
            return Err("expected an index guard and three arms".into());
        };
        let [var] = self.pattern(hit.pat, "Var")? else {
            return Err("expected an index".into());
        };
        let E::Binary(op, l, r) = hit.guard.ok_or("missing index guard")?.kind else {
            return Err("expected a comparison".into());
        };
        if self.resolve(l)? != Res::Local(binding(var)?) || self.resolve(r)? != Res::Local(slot) {
            return Err("wrong index guard operands".into());
        }
        let test = match op.node {
            BinOpKind::Eq => "eq",
            BinOpKind::Ne => "ne",
            _ => return Err("unsupported comparison".into()),
        };
        self.atoms(miss.pat)?;
        let branch = |a: &Arm<'tcx>, tag| {
            let env = self.branch(a.pat, tag)?;
            self.node(a.body, |call| {
                if let E::Call(f, [child, n, v]) = call.kind
                    && self.resolve(f)?.opt_def_id() == Some(self.entry)
                    && self.resolve(n)? == Res::Local(slot)
                    && self.resolve(v)? == Res::Local(replacement)
                {
                    return self.place(env, child);
                }
                Err("recursive call changed the index or shared argument".into())
            })
        };
        Ok(
            json!({"test":test,"hit":self.leaf(hit.body,replacement)?, "miss":self.leaf(miss.body,replacement)?,
            "add":branch(add,"Add")?, "mul":branch(mul,"Mul")?}),
        )
    }
}

pub(super) fn lower(tcx: TyCtxt<'_>, transform: bool) -> Check<Value> {
    let key = if transform {
        "substitution::substitute"
    } else {
        "expressions::simplifier::simplify"
    };
    let entry = local(tcx, DefKind::Fn, key)?;
    let id = entry.expect_local();
    let body = tcx.hir_body_owned_by(id);
    let mir = tcx.optimized_mir(entry);
    let result = mir.return_ty();
    let tree = result.ty_adt_def().ok_or("expected a tree result")?.did();
    if path(tcx, tree) != "expressions::simplifier::Expr"
        || tcx.data_layout.pointer_size().bits() != 64
    {
        return Err("expected the 64-bit Expr representation".into());
    }
    let params = mir
        .args_iter()
        .map(|i| mir.local_decls[i].ty)
        .collect::<Vec<_>>();
    match params.as_slice() {
        [t] if !transform && *t == result => (),
        [t, n, r]
            if transform
                && *t == result
                && *n == tcx.types.usize
                && matches!(r.kind(),ty::Ref(_,inner,m) if inner==result && !m.is_mut()) => {}
        _ => return Err(format!("unexpected signature of {key}")),
    }
    let visitor = Visitor {
        tcx,
        types: tcx.typeck(id),
        entry,
        tree,
        input: binding(body.params[0].pat)?,
    };
    let E::Block(block, None) = body.value.kind else {
        return Err("expected function body".into());
    };
    if !block.stmts.iter().all(
        |s| matches!(s.kind,StmtKind::Item(i) if matches!(tcx.def_kind(i.owner_id), DefKind::Use)),
    ) {
        return Err("unexpected statement before the match".into());
    }
    let E::Match(scrutinee, arms, _) = block.expr.ok_or("missing function result")?.kind else {
        return Err("expected a match".into());
    };
    if visitor.resolve(scrutinee)? != Res::Local(visitor.input)
        || arms
            .iter()
            .skip(usize::from(transform))
            .any(|a| a.guard.is_some())
    {
        return Err("wrong scrutinee or extra guards".into());
    }
    if transform {
        visitor.substitution(
            arms,
            binding(body.params[1].pat)?,
            binding(body.params[2].pat)?,
        )
    } else {
        let [atom, add, mul] = arms else {
            return Err("expected atoms and two branches".into());
        };
        visitor.atoms(atom.pat)?;
        let atom_env = Locals {
            left: visitor.input,
            right: visitor.input,
        };
        Ok(json!({"atom":visitor.simplify(atom_env,atom.body)?,
            "add":visitor.simplify(visitor.branch(add.pat,"Add")?,add.body)?,
            "mul":visitor.simplify(visitor.branch(mul.pat,"Mul")?,mul.body)?}))
    }
}
