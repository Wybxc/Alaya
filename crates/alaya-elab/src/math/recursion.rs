//! A structural definition elaborates to an ordinary application of the
//! library recursor. Its result is a function of all remaining arguments.
//! No recursive symbol, claimed equation or proof axiom enters the archive.
use crate::logic::{Scope, error, path, plain, unannotated_pat};
use crate::{Result, Term, Ty};
use syn::{Expr, ExprMatch, Pat};

fn pattern(p: &Pat) -> Result<(String, Vec<String>)> {
    unannotated_pat(p)?;
    let (ctor, fields) = match p {
        Pat::Ident(_) => return Ok((plain(p)?, vec![])),
        Pat::Path(p) if p.qself.is_none() => (&p.path, vec![]),
        Pat::TupleStruct(p) if p.qself.is_none() => (
            &p.path,
            p.elems
                .iter()
                .map(|x| match x {
                    Pat::Wild(_) => Ok(String::new()),
                    _ => plain(x),
                })
                .collect::<Result<Vec<_>>>()?,
        ),
        _ => return Err(error(p, "expected a constructor and field names")),
    };
    if ctor.leading_colon.is_some() || ctor.segments.iter().any(|x| !x.arguments.is_empty()) {
        return Err(error(ctor, "expected a constructor name"));
    }
    let id = path(ctor)?;
    Ok((id.strip_prefix("List.").unwrap_or(&id).into(), fields))
}

/// Move the constructor fields outside the parameter telescope. In the
/// successor arm the innermost variable before conversion is a placeholder
/// for the declared function. Only applications to the tail survive.
struct Branch {
    elem: Ty,
    arity: usize,
    key: usize,
    step: bool,
}

impl Branch {
    fn close(&self, t: &Term, depth: usize) -> Result<Term> {
        let n = self.arity;
        let rec = depth + n - 1;
        match t {
            Term::Var(i) if *i >= depth => {
                let i = i - depth;
                let extra = if self.step { 3 } else { 0 };
                if i < extra {
                    return match i {
                        0 => {
                            Err("recursive reference needs a fully applied call on the tail".into())
                        }
                        _ => Ok(Term::Var(rec + i)),
                    };
                }
                let index = i - extra;
                let key = n - 1 - self.key;
                if index == key {
                    return Ok(if self.step {
                        Term::poly("List.cons", [self.elem.clone()])
                            .app(Term::Var(rec + 2))
                            .app(Term::Var(rec + 1))
                    } else {
                        Term::poly("List.nil", [self.elem.clone()])
                    });
                }
                Ok(Term::Var(depth + index - usize::from(index > key)))
            }
            Term::Lam(ty, body) => Ok(Term::lam(ty.clone(), self.close(body, depth + 1)?)),
            Term::App(f, x) => {
                if self.step {
                    let mut head = t;
                    let mut args = vec![];
                    while let Term::App(g, a) = head {
                        args.push(a.as_ref());
                        head = g;
                    }
                    if head == &Term::Var(depth) && args.len() >= n {
                        args.reverse();
                        if args[self.key] != &Term::Var(depth + 1) {
                            return Err(
                                "recursive call must use the tail of the matched list".into()
                            );
                        }
                        let mut out = Term::Var(rec);
                        for (i, arg) in args.iter().enumerate() {
                            if i != self.key {
                                out = out.app(self.close(arg, depth)?);
                            }
                        }
                        return Ok(out);
                    }
                }
                Ok(self.close(f, depth)?.app(self.close(x, depth)?))
            }
            _ => Ok(t.clone()),
        }
    }
}

pub(super) fn structural(scope: &Scope<'_>, id: &str, m: &ExprMatch, result: &Ty) -> Result<Term> {
    let Expr::Path(subject) = &*m.expr else {
        return Err(error(&m.expr, "expected a list parameter"));
    };
    let Some(key) = scope
        .vars
        .iter()
        .position(|(name, _)| subject.qself.is_none() && subject.path.is_ident(name))
    else {
        return Err(error(subject, "expected a list parameter"));
    };
    let Ty::Con(family, ts) = &scope.vars[key].1 else {
        return Err(error(subject, "expected a list parameter"));
    };
    let [elem] = ts.as_slice() else {
        return Err(error(subject, "expected a list parameter"));
    };
    if family != "List"
        || !scope
            .profile
            .catalog
            .constants
            .iter()
            .any(|c| c.id == "List.recurse")
    {
        return Err(error(
            subject,
            "no structural definition rule for this type",
        ));
    }
    let mut parameters = scope.vars.clone();
    let rec_ty = parameters
        .iter()
        .rev()
        .fold(result.clone(), |b, (_, a)| a.clone().arrow(b));
    let (_, list) = parameters.remove(key);
    let motive = parameters
        .iter()
        .rev()
        .fold(result.clone(), |b, (_, a)| a.clone().arrow(b));
    let mut branch = Branch {
        elem: elem.clone(),
        arity: scope.vars.len(),
        key,
        step: false,
    };
    let (mut base, mut step) = (None, None);
    for arm in &m.arms {
        if !arm.attrs.is_empty() || arm.guard.is_some() || !m.attrs.is_empty() {
            return Err(error(arm, "unexpected modifiers on a structural case"));
        }
        let (label, fields) = pattern(&arm.pat)?;
        let mut local = scope.clone();
        branch.step = match (label.as_str(), fields.as_slice()) {
            ("Nil", []) if base.is_none() => false,
            ("Cons", [a, xs]) if step.is_none() => {
                local.push(a.clone(), elem.clone())?;
                local.push(xs.clone(), list.clone())?;
                local.push(id.into(), rec_ty.clone())?;
                true
            }
            _ => {
                return Err(error(
                    &arm.pat,
                    "expected exactly one Nil and one Cons(item, tail) case",
                ));
            }
        };
        let expr = match &*arm.body {
            Expr::Block(b) if b.label.is_none() && b.attrs.is_empty() => {
                let [syn::Stmt::Expr(expr, None)] = b.block.stmts.as_slice() else {
                    return Err(error(b, "expected a mathematical expression"));
                };
                expr
            }
            e => e,
        };
        let (_, term) = local.value(expr, Some(result))?;
        let mut body = branch.close(&term, 0).map_err(|msg| error(expr, msg))?;
        for (_, ty) in parameters.iter().rev() {
            body = Term::lam(ty.clone(), body);
        }
        if branch.step {
            step = Some(Term::lam(
                elem.clone(),
                Term::lam(list.clone(), Term::lam(motive.clone(), body)),
            ));
        } else {
            base = Some(body);
        }
    }
    let (Some(base), Some(step)) = (base, step) else {
        return Err(error(m, "incomplete structural definition"));
    };
    let arg = |i| Term::Var(scope.vars.len() - 1 - i);
    Ok(Term::poly("List.recurse", [elem.clone(), motive])
        .apps([base, step, arg(key)])
        .apps((0..scope.vars.len()).filter(|i| *i != key).map(arg)))
}

/// Recover the original argument order for diagnostics. Only use a name
/// when both branches match that definition at the actual type arguments.
/// The checked expression itself always contains the expanded term.
#[cfg(feature = "language")]
impl super::LocalDefinitions {
    pub(crate) fn structural_call<'a>(
        &self,
        types: &[Ty],
        reversed: &[&'a Term],
    ) -> Option<(&str, Vec<&'a Term>)> {
        self.members.iter().find_map(|def| {
            let mut t = &def.body;
            let mut values = vec![None; def.args.len()];
            let mut args = reversed.iter().copied();
            while let Term::App(f, x) = t
                && let Term::Var(i) = **x
            {
                values[def.args.len().checked_sub(i + 1)?] = Some(args.next()?);
                t = f;
            }
            let (step, base) = (args.next()?, args.next()?);
            if args.next().is_some() {
                return None;
            }
            let (formal, zero, next) = t.binary_args("List.recurse").ok()?;
            let mut slots = vec![None; def.params];
            for (pattern, ty) in formal.iter().zip(types) {
                crate::logic::bind_types(pattern, ty, &mut slots).ok()?;
            }
            let ts = slots.into_iter().collect::<Option<Vec<_>>>()?;
            if zero.instantiate(&ts).ok()? != *base || next.instantiate(&ts).ok()? != *step {
                return None;
            }
            Some((def.id.as_str(), values.into_iter().collect::<Option<_>>()?))
        })
    }
}
