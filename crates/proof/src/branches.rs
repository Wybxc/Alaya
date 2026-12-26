use crate::{
    Arm, Code, Hint, Invocation, Split,
    calls::Context,
    logic::{error, plain, site},
};
use alaya::{Result, Term, Ty};
use syn::{Expr, ExprIf, ExprMatch, Pat, Stmt, Token, punctuated::Punctuated};

struct Cases {
    split: Split,
    family: Option<String>,
    bindings: Vec<(String, Vec<Ty>, Term)>,
}

impl Cases {
    fn label(&self, path: &syn::Path) -> Result<String> {
        if path.leading_colon.is_some() || path.segments.iter().any(|s| !s.arguments.is_empty()) {
            return Err(error(path, "expected a constructor label or Family::Label"));
        }
        let id = crate::logic::path(path)?;
        let (owner, label) = crate::logic::constructor_path(&id);
        if owner.is_some() && owner != self.family.as_deref() {
            return Err(error(
                path,
                "constructor qualifier differs from the matched family",
            ));
        }
        Ok(label.to_owned())
    }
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

    fn cases(&self, e: &ExprMatch, default: &Hint) -> Result<Cases> {
        // Covers are normal polymorphic rules. The theorem determines the types
        // of pattern fields. No theorem conclusion is sent to the frontend.
        if let Expr::Call(call) = &*e.expr
            && let Expr::Path(path) = &*call.func
            && let Some(id) = self.rule_id(&path.path)?
            && let Some(cover) = self.scope.profile.covers.iter().find(|c| c.id == id)
        {
            if path.qself.is_some() {
                return Err(error(path, "qualified self is unsupported in a cover"));
            }
            let decl = self
                .schema(&path.path, self.scope.vars.len())?
                .ok_or_else(|| error(path, "missing cover declaration"))?;
            let args: Vec<_> = call.args.iter().collect();
            let goal = self.goal()?;
            let (applied, mut hint, consumed) = if self.explicit {
                let h = crate::statements::selected(self, &e.attrs, default)?;
                if !h.2.is_empty() {
                    return Err(error(call, "supply cover evidence as arguments"));
                }
                let target = crate::calls::Target::Cover {
                    motive: &goal,
                    premises: cover.premises,
                };
                let (instance, count) =
                    decl.recover(&self.scope, &self.facts, &path.path, &args, target, |arg| {
                        self.proof_type(arg)
                    })?;
                (instance, Some(h), count)
            } else {
                let instance = decl.apply(&self.scope, &path.path, &args)?;
                if instance.invocation.2.len() != args.len() {
                    return Err(error(call, "wrong number of cover arguments"));
                }
                (instance, None, args.len())
            };
            let (ty, body) = applied.formula.bind("Forall")?;
            if *ty != Ty::Prop {
                return Err(error(e, "cover must quantify over the goal"));
            }
            let target = body.open(&goal)?;
            let mut formula = &target;
            for i in 0..cover.premises {
                let (_, p, next) = formula.binary_args("Imp")?;
                if let Some(h) = &mut hint {
                    let arg = args
                        .get(consumed + i)
                        .ok_or_else(|| error(call, "missing cover premise"))?;
                    h.add_at(self, arg, Some(p))?;
                }
                formula = next;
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
                split: Split::Cover(applied.invocation, cover.premises, hint),
                family: None,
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
            family: Some(id),
            bindings,
        })
    }

    pub fn by_value(&self, e: &ExprMatch, hint: &Hint) -> Result<Code> {
        self.by_value_with(e, hint, &[])
    }

    pub(crate) fn by_value_with(
        &self,
        e: &ExprMatch,
        hint: &Hint,
        definitions: &[crate::functions::Abbreviation],
    ) -> Result<Code> {
        if self.explicit {
            crate::logic::evidence_attributes(&e.expr)?;
        } else {
            crate::logic::unannotated(&e.expr)?;
        }
        let mut cases = self.cases(e, hint)?;
        if !e.attrs.is_empty() {
            let Split::Cover(_, _, spec) = &mut cases.split else {
                return Err(error(e, "only a cover accepts proofs of premises"));
            };
            if !self.explicit {
                *spec = Some(crate::statements::selected(self, &e.attrs, hint)?);
            }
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
                    Pat::TupleStruct(t) if t.qself.is_none() => {
                        (cases.label(&t.path)?, t.elems.iter().collect::<Vec<_>>())
                    }
                    Pat::Path(t) if t.qself.is_none() => (cases.label(&t.path)?, vec![]),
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
                let mut fact_pattern = None;
                let mut name = given.clone();
                if matches!(&cases.split, Split::Cover(..)) && fields.len() == types.len() + 1 {
                    if name.is_some() {
                        return Err(error(p, "duplicate case binder"));
                    }
                    let pat = fields.pop().ok_or("missing case binder")?;
                    if self.explicit {
                        fact_pattern = Some(pat);
                    } else {
                        name = Some(plain(pat)?);
                    }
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
                if self.explicit && matches!(cases.split, Split::Value(_)) {
                    child.facts.enter_arm(child.scope.vars.len(), premise)?;
                }
                let prefix = definitions
                    .iter()
                    .enumerate()
                    .map(|(i, def)| def.enter(&mut child, types.len(), i))
                    .collect::<Result<Vec<_>>>()?;
                let body = if let Some(pat) = fact_pattern {
                    let parts = crate::functions::Pattern::bind(&mut child, pat, premise)?;
                    let (source, code) = parts.wrap(child.arm(&arm.body, hint)?);
                    name = Some(source);
                    code
                } else {
                    if let Some(n) = &name {
                        child.note(n, premise.clone())?;
                    }
                    child.arm(&arm.body, hint)?
                };
                let body = prefix.into_iter().rev().fold(body, |rest, (at, value)| {
                    Code::Let(at, value, Box::new(rest))
                });
                arms.push(Arm(label, types.len(), body, name));
            }
        }
        Ok(Code::Eliminate(site(e), cases.split, arms))
    }
}
