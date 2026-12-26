use crate::{
    Arm, Code, Hint, Invocation, Split,
    calls::Context,
    logic::{error, plain, site},
};
use alaya::{Result, Term, Ty};
use syn::{Expr, ExprIf, ExprMatch, Pat, Stmt, Token, punctuated::Punctuated};

struct Cases {
    split: Split,
    bindings: Vec<(String, Vec<Ty>, Term)>,
}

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
        let (mut pos, mut neg) = (self.clone(), self.clone());
        let cond = self.scope.prop(&e.cond)?;
        let (left, right) = match e.attrs.as_slice() {
            [] => (None, None),
            [a] if a.path().is_ident("given") => {
                let names = a
                    .parse_args_with(Punctuated::<syn::Ident, Token![,]>::parse_terminated)
                    .map_err(crate::lower::message)?;
                if names.len() != 2 {
                    return Err(error(e, "expected positive and negative case names"));
                }
                let (yes, no) = (names[0].to_string(), names[1].to_string());
                pos.note(&yes, cond.clone())?;
                neg.note(
                    &no,
                    Term::imp(cond.clone(), Term::Const("False".into(), vec![])),
                )?;
                (Some(yes), Some(no))
            }
            _ => return Err(error(e, "unexpected branch attribute")),
        };
        if self.explicit && e.else_branch.is_none() {
            return Err(error(e, "an if expression needs both branches"));
        }
        let principle = Invocation("proof.if".into(), vec![], vec![cond]);
        let yes = pos.block(&e.then_branch, hint)?;
        let no = if let Some((_, other)) = &e.else_branch {
            neg.arm(other, hint)?
        } else {
            Code::Ret(site(e), None, hint.clone())
        };
        Ok(Code::Eliminate(
            site(e),
            Split::Cover(principle, 0, None),
            vec![
                Arm("case0".into(), 0, yes, left),
                Arm("case1".into(), 0, no, right),
            ],
        ))
    }

    fn cases(&self, e: &ExprMatch) -> Result<Cases> {
        // Covers are normal polymorphic rules. The theorem determines the types
        // of pattern fields. No theorem conclusion is sent to the frontend.
        if let Expr::Call(call) = &*e.expr
            && let Expr::Path(path) = &*call.func
            && let Some(id) = self.rule_id(&path.path)?
            && let Some(cover) = self.scope.profile.covers.iter().find(|c| c.id == id)
        {
            let ts = self.scope.type_args(&path.path)?;
            let rule = self.scope.profile.catalog.theorem(&id)?;
            if ts.len() != rule.params {
                return Err(error(path, "wrong type arity for cover"));
            }
            let schema = rule.statement.instantiate(&ts)?;
            let mut t = &schema;
            let mut args = vec![];
            for arg in &call.args {
                let (ty, rest) = t.bind("Forall")?;
                args.push(self.scope.value(arg, Some(ty))?.1);
                t = rest;
            }
            let applied = schema.specialize(&args)?;
            let (ty, body) = applied.bind("Forall")?;
            let target = body.open(&self.goal()?)?;
            let mut formula = &target;
            if *ty != Ty::Prop {
                return Err(error(e, "cover must quantify over the goal"));
            }
            for _ in 0..cover.premises {
                formula = formula.binary_args("Imp")?.2
            }
            let mut bindings = vec![];
            for (label, n) in &cover.cases {
                let (_, mut arm, next) = formula.binary_args("Imp")?;
                let mut types = vec![];
                for _ in 0..*n {
                    let (ty, rest) = arm.bind("Forall")?;
                    types.push(ty.clone());
                    arm = rest;
                }
                let (_, premise, _) = arm.binary_args("Imp")?;
                bindings.push((label.clone(), types, premise.clone()));
                formula = next;
            }
            return Ok(Cases {
                split: Split::Cover(Invocation(id, ts, args), cover.premises, None),
                bindings,
            });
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
        let mut bindings = vec![];
        for ctor in &family.cases {
            let decl = self
                .scope
                .profile
                .catalog
                .constants
                .iter()
                .find(|d| d.id == ctor.id)
                .ok_or_else(|| error(e, "missing constructor signature"))?;
            let mut ty = decl.ty.instantiate(&args)?;
            let mut fields = vec![];
            for _ in 0..ctor.fields {
                let Ty::Arrow(dom, cod) = ty else {
                    return Err(error(e, "not a constructor field"));
                };
                fields.push(*dom);
                ty = *cod;
            }
            if ty != Ty::Con(id.clone(), args.clone()) {
                return Err(error(e, "wrong constructor type"));
            }
            let n = fields.len();
            let value =
                Term::Const(ctor.id.clone(), args.clone()).apps((0..n).rev().map(Term::Var));
            bindings.push((
                ctor.label.clone(),
                fields,
                Term::eq(ty, subject.shift(n)?, value),
            ));
        }
        Ok(Cases {
            split: Split::Value(subject),
            bindings,
        })
    }

    pub fn by_value(&self, e: &ExprMatch, hint: &Hint) -> Result<Code> {
        crate::logic::unannotated(&e.expr)?;
        let mut cases = self.cases(e)?;
        if !e.attrs.is_empty() {
            let Split::Cover(_, _, spec) = &mut cases.split else {
                return Err(error(e, "only a cover accepts proofs of premises"));
            };
            *spec = Some(crate::statements::selected(self, &e.attrs, hint)?);
        }
        let mut arms = vec![];
        for arm in &e.arms {
            let given = match arm.attrs.as_slice() {
                [] => None,
                [a] if a.path().is_ident("given") => Some(
                    a.parse_args::<syn::Ident>()
                        .map_err(crate::lower::message)?
                        .to_string(),
                ),
                _ => return Err(error(arm, "unexpected case attribute")),
            };
            if arm.guard.is_some() {
                return Err(error(
                    arm,
                    "arm guards require a separate proof of coverage",
                ));
            }
            crate::logic::unannotated_pat(&arm.pat)?;
            let patterns = match &arm.pat {
                Pat::Or(p) => p.cases.iter().collect(),
                p => vec![p],
            };
            for p in patterns {
                let (label, mut fields) = match p {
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
                let (_, types, premise) = cases
                    .bindings
                    .iter()
                    .find(|(n, _, _)| *n == label)
                    .ok_or_else(|| error(p, format!("unknown pattern {label}")))?;
                let mut name = given.clone();
                if matches!(&cases.split, Split::Cover(..)) && fields.len() == types.len() + 1 {
                    if name.is_some() {
                        return Err(error(p, "duplicate case binder"));
                    }
                    name = Some(plain(fields.pop().ok_or("missing case binder")?)?);
                }
                if fields.len() != types.len() {
                    return Err(error(p, "wrong pattern arity"));
                }
                let mut child = self.clone();
                for (field, ty) in fields.iter().zip(types) {
                    let name = if matches!(field, Pat::Wild(_)) {
                        String::new()
                    } else {
                        plain(field)?
                    };
                    child.push_value(name, ty.clone())?;
                }
                if let Some(n) = &name {
                    child.note(n, premise.clone())?;
                }
                arms.push(Arm(label, types.len(), child.arm(&arm.body, hint)?, name));
            }
        }
        Ok(Code::Eliminate(site(e), cases.split, arms))
    }
}
