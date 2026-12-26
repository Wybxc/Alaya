use crate::{
    Code, Hint, Invocation, Split,
    calls::Context,
    logic::{error, plain, site},
};
use alaya::{Result, Ty};
use syn::{Expr, ExprIf, ExprMatch, Pat, Stmt};

impl Context<'_> {
    fn arm(&self, e: &Expr, hint: &Hint) -> Result<Code> {
        if let Expr::Block(b) = e {
            if b.label.is_some() || !b.attrs.is_empty() {
                return Err(error(e, "unexpected block modifiers"));
            }
            self.block(&b.block, hint)
        } else {
            self.stmts(&[Stmt::Expr(e.clone(), None)], site(e), hint)
        }
    }

    pub fn conditional(&self, e: &ExprIf, hint: &Hint) -> Result<Code> {
        if !e.attrs.is_empty() {
            return Err(error(e, "unexpected branch attribute"));
        }
        let cond = self.scope.prop(&e.cond)?;
        let principle = Invocation("proof.if".into(), vec![], vec![cond]);
        let yes = self.block(&e.then_branch, hint)?;
        let no = if let Some((_, other)) = &e.else_branch {
            self.arm(other, hint)?
        } else {
            Code::Ret(site(e), None, hint.clone())
        };
        Ok(Code::Eliminate(
            site(e),
            Split::Cover(principle, 0),
            vec![("case0".into(), 0, yes), ("case1".into(), 0, no)],
        ))
    }

    pub fn by_value(&self, e: &ExprMatch, hint: &Hint) -> Result<Code> {
        if !e.attrs.is_empty() {
            return Err(error(e, "unexpected match attribute"));
        }
        let (ty, subject) = self.scope.value(&e.expr, None)?;
        let Ty::Con(id, args) = ty else {
            return Err(error(e, "expected a data type"));
        };
        let family = self
            .scope
            .profile
            .families
            .iter()
            .find(|t| t.id == id)
            .ok_or_else(|| error(e, format!("no eliminator for {id}")))?;
        let mut arms = vec![];
        for arm in &e.arms {
            if !arm.attrs.is_empty() || arm.guard.is_some() {
                return Err(error(
                    arm,
                    "arm guards require a separate proof of coverage",
                ));
            }
            let patterns = match &arm.pat {
                Pat::Or(p) => p.cases.iter().collect(),
                p => vec![p],
            };
            for p in patterns {
                let (label, fields) = match p {
                    Pat::TupleStruct(t) if t.qself.is_none() && t.path.get_ident().is_some() => (
                        t.path.get_ident().unwrap().to_string(),
                        t.elems.iter().collect::<Vec<_>>(),
                    ),
                    Pat::Ident(_) => (plain(p)?, vec![]),
                    Pat::Lit(b) if matches!(b.lit, syn::Lit::Bool(_)) => {
                        let syn::Lit::Bool(x) = &b.lit else {
                            unreachable!()
                        };
                        (x.value.to_string(), vec![])
                    }
                    _ => return Err(error(p, "expected a constructor pattern")),
                };
                let ctor = family
                    .cases
                    .iter()
                    .find(|c| c.label == label)
                    .ok_or_else(|| error(p, format!("unknown constructor {label} for {id}")))?;
                if ctor.fields != fields.len() {
                    return Err(error(p, "wrong constructor arity"));
                }
                let decl = self
                    .scope
                    .profile
                    .catalog
                    .constants
                    .iter()
                    .find(|d| d.id == ctor.id)
                    .ok_or_else(|| error(p, "missing constructor signature"))?;
                let mut ty = decl.ty.instantiate(&args)?;
                let mut child = self.clone();
                for field in fields {
                    let Ty::Arrow(dom, cod) = ty else {
                        return Err(error(field, "not a constructor field"));
                    };
                    let name = if matches!(field, Pat::Wild(_)) {
                        String::new()
                    } else {
                        plain(field)?
                    };
                    child.scope.push(name, *dom)?;
                    ty = *cod;
                }
                if ty != Ty::Con(id.clone(), args.clone()) {
                    return Err(error(p, "wrong constructor type"));
                }
                arms.push((label, ctor.fields, child.arm(&arm.body, hint)?));
            }
        }
        Ok(Code::Eliminate(site(e), Split::Value(subject), arms))
    }
}
