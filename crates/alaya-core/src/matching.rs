//! Typed first-order matching shared by application, calculation and search.
//! A local lemma's ambient parameters are rigid. Only quantifiers we opened
//! and a library rule's declared parameters are holes.
use crate::{Builder, Catalog, Inference as I, Result, ScopeId, StepId, Term, Theorem, Ty};

#[derive(Default)]
struct Substitution {
    types: Vec<Option<Ty>>,
    extra: usize,
    terms: Vec<Option<Term>>,
}

fn assign<T: Eq>(slot: &mut Option<T>, value: T) -> bool {
    if let Some(old) = slot {
        *old == value
    } else {
        *slot = Some(value);
        true
    }
}

impl Substitution {
    fn ty(&mut self, a: &Ty, b: &Ty) -> bool {
        match (a, b) {
            (Ty::Param(i), _) if *i >= self.types.len() => a == b,
            (Ty::Param(i), value) => self
                .types
                .get_mut(*i)
                .is_some_and(|slot| assign(slot, value.clone())),
            (Ty::Prop, Ty::Prop) => true,
            (Ty::Con(f, xs), Ty::Con(g, ys)) => {
                f == g && xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| self.ty(x, y))
            }
            (Ty::Arrow(a, b), Ty::Arrow(x, y)) => self.ty(a, x) && self.ty(b, y),
            _ => false,
        }
    }

    fn term(&mut self, pattern: &Term, t: &Term, depth: usize) -> bool {
        match (pattern, t) {
            (Term::Var(i), _) if *i >= depth => {
                // Holes are in quantifier order. A match may depend on the
                // ambient scope, but never on a binder local to the pattern.
                let relative = *i - depth;
                if relative >= self.terms.len() {
                    return *t == Term::Var(*i - self.terms.len() + self.extra);
                }
                let index = self.terms.len() - relative - 1;
                let Ok(value) = t.rename(0, &|j, bound| {
                    j.checked_sub(depth)
                        .map(|k| Term::Var(k + bound))
                        .ok_or_else(|| "would capture a bound variable".into())
                }) else {
                    return false;
                };
                assign(&mut self.terms[index], value)
            }
            (Term::Var(i), Term::Var(j)) => i == j,
            (Term::Const(f, xs), Term::Const(g, ys)) => {
                f == g && xs.len() == ys.len() && xs.iter().zip(ys).all(|(a, b)| self.ty(a, b))
            }
            (Term::Lam(a, x), Term::Lam(b, y)) => self.ty(a, b) && self.term(x, y, depth + 1),
            (Term::App(f, x), Term::App(g, y)) => self.term(f, g, depth) && self.term(x, y, depth),
            _ => false,
        }
    }
}

#[derive(Clone)]
pub(crate) struct Schema {
    pub theorem: Theorem,
    pub local: Option<StepId>,
}

impl Schema {
    pub fn global(rule: &Theorem) -> Self {
        Self {
            theorem: rule.clone(),
            local: None,
        }
    }
    pub fn local(id: String, statement: Term, step: StepId) -> Self {
        Self {
            theorem: Theorem {
                id,
                statement,
                params: 0,
            },
            local: Some(step),
        }
    }

    pub fn binders(&self) -> (Vec<Ty>, &Term) {
        let mut body = &self.theorem.statement;
        let mut doms = vec![];
        while let Ok((dom, p)) = body.bind("Forall") {
            doms.push(dom.clone());
            body = p;
        }
        (doms, body)
    }

    pub fn instance(&self, args: Vec<Term>, ts: Vec<Ty>, extra: usize) -> Result<Instance> {
        let statement = if self.local.is_some() {
            self.theorem.statement.shift(extra)?.specialize(&args)?
        } else {
            self.theorem.instantiate(&ts, &args)?
        };
        Ok(Instance {
            id: self.theorem.id.clone(),
            local: self.local,
            args,
            ts,
            statement,
        })
    }

    /// Match the conclusion or one side of an equation. Report a successful
    /// structural match that left some arguments undetermined separately.
    pub fn match_at(
        &self,
        ctx: &MatchContext<'_>,
        doms: &[Ty],
        pat: &Term,
        target: &Term,
    ) -> Result<Matched> {
        let mut sub = Substitution {
            types: vec![None; self.theorem.params],
            terms: vec![None; doms.len()],
            extra: ctx.extra,
        };
        if !sub.term(pat, target, 0) {
            return Ok(Matched::Mismatch);
        }
        let mut args = vec![];
        for (i, (dom, term)) in doms.iter().zip(std::mem::take(&mut sub.terms)).enumerate() {
            let Some(x) = term else {
                return Ok(Matched::Missing(format!("argument {} ({dom})", i + 1)));
            };
            if !sub.ty(dom, &ctx.db.infer(ctx.params, ctx.vars, &x)?) {
                return Ok(Matched::Mismatch);
            }
            args.push(x);
        }
        let mut ts = vec![];
        for (i, arg) in sub.types.into_iter().enumerate() {
            let Some(t) = arg else {
                return Ok(Matched::Missing(format!("type parameter {}", Ty::Param(i))));
            };
            ts.push(t);
        }
        Ok(Matched::Found(self.instance(args, ts, ctx.extra)?))
    }

    /// Instantiate from explicit arguments, inferring the type arguments.
    pub fn specialize(&self, ctx: &MatchContext<'_>, args: Vec<Term>) -> Result<Instance> {
        let (doms, _) = self.binders();
        if args.len() > doms.len() {
            return Err(format!(
                "{} expects at most {} arguments",
                self.theorem.id,
                doms.len()
            ));
        }
        let mut sub = Substitution {
            types: vec![None; self.theorem.params],
            ..Default::default()
        };
        for (i, (a, x)) in doms.iter().zip(&args).enumerate() {
            let ty = ctx.db.infer(ctx.params, ctx.vars, x)?;
            if !sub.ty(a, &ty) {
                return Err(format!(
                    "{} argument {} has type {ty}, expected {a}",
                    self.theorem.id,
                    i + 1
                ));
            }
        }
        let ts = sub
            .types
            .into_iter()
            .enumerate()
            .map(|(i, x)| x.ok_or_else(|| format!("cannot infer type parameter {}", Ty::Param(i))))
            .collect::<Result<_>>()?;
        self.instance(args, ts, ctx.extra)
    }
}

pub(crate) struct MatchContext<'a> {
    pub db: &'a Catalog,
    pub params: usize,
    pub vars: &'a [Ty],
    pub extra: usize,
}

pub(crate) enum Matched {
    Mismatch,
    Missing(String),
    Found(Instance),
}

pub(crate) struct Instance {
    pub id: String,
    local: Option<StepId>,
    args: Vec<Term>,
    ts: Vec<Ty>,
    pub statement: Term,
}

impl Instance {
    pub fn emit(self, b: &mut Builder, scope: ScopeId, crossed: &[ScopeId]) -> StepId {
        let mut h = if let Some(id) = self.local {
            crossed
                .iter()
                .fold(id, |prev, &s| b.step(s, I::Weaken(prev)))
        } else {
            b.step(scope, I::Fact(self.id, self.ts))
        };
        if !self.args.is_empty() {
            h = b.step(scope, I::Specialize(h, self.args));
        }
        h
    }
}
