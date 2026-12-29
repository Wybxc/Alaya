//! Typed, innermost-first rewriting. A selected occurrence compiles to
//! ordinary facts, specialization, congruence, and function extensionality.
use crate::matching::{Instance, MatchContext, Matched, Schema};
use crate::{
    Builder, Catalog, Direction, Edge, Inference as I, Result, ScopeId, StepId, Term, Ty, chain,
};

struct Rule {
    schema: Schema,
    direction: Direction,
    binders: Vec<Ty>,
    pattern: Term,
}

// A separate application path on each side of a binder.
pub(crate) struct Change {
    path: Vec<Edge>,
    pub output: Term,
    reason: Reason,
}

enum Reason {
    Instance(Instance, Direction),
    UnderLambda(Ty, Term, Box<Change>),
}

impl Change {
    pub fn rule(&self) -> &str {
        match &self.reason {
            Reason::Instance(i, _) => &i.id,
            Reason::UnderLambda(_, _, inner) => inner.rule(),
        }
    }
    pub fn emit(self, b: &mut Builder, scope: ScopeId, before: &Term) -> (Term, StepId) {
        self.emit_in(b, scope, before, &mut vec![])
    }
    fn emit_in(
        self,
        b: &mut Builder,
        scope: ScopeId,
        before: &Term,
        crossed: &mut Vec<ScopeId>,
    ) -> (Term, StepId) {
        let (proof, direction) = match self.reason {
            Reason::Instance(i, dir) => (i.emit(b, scope, crossed), dir),
            Reason::UnderLambda(ty, body, inner) => {
                let child = b.variable(scope, ty);
                crossed.push(child);
                let (_, id) = inner.emit_in(b, child, &body, crossed);
                let h = b.step(scope, I::Funext(id));
                if self.path.is_empty() {
                    return (self.output, h);
                }
                (h, Direction::Forward)
            }
        };
        let mut path = self.path;
        path.reverse();
        let evidence = b.step(
            scope,
            I::Rewrite(proof, direction, path, before.clone(), self.output.clone()),
        );
        (self.output, evidence)
    }
}

impl Rule {
    fn at(&self, ctx: &MatchContext<'_>, t: &Term) -> Result<Option<Change>> {
        let Matched::Found(i) = self.schema.match_at(ctx, &self.binders, &self.pattern, t)? else {
            return Ok(None);
        };
        let (_, l, r) = i.statement.equation()?;
        let (from, to) = if self.direction == Direction::Forward {
            (l, r)
        } else {
            (r, l)
        };
        if from != t || from == to {
            return Ok(None);
        }
        Ok(Some(Change {
            path: Vec::new(),
            output: to.clone(),
            reason: Reason::Instance(i, self.direction),
        }))
    }
}

/// The step proves equality from the input to `term` in the caller's scope.
#[derive(Debug)]
pub struct Simplification {
    pub term: Term,
    pub proof: StepId,
    pub rewrites: usize,
}

/// Rules are ordinary quantified equations in the caller's library. Fuel
/// counts successful rewrites, including those under lambdas.
pub struct Simplifier<'a> {
    catalog: &'a Catalog,
    rules: Vec<Rule>,
    pub fuel: usize,
}

impl<'a> Simplifier<'a> {
    pub fn new(catalog: &'a Catalog) -> Self {
        Self {
            catalog,
            rules: vec![],
            fuel: 256,
        }
    }
    /// Earlier rules take precedence. A match must determine every parameter.
    pub fn add(&mut self, id: &str, direction: Direction) -> Result<&mut Self> {
        let t = self.catalog.theorem(id)?;
        self.catalog.infer(t.params, &[], &t.statement)?;
        self.add_schema(Schema::global(t), direction)?;
        Ok(self)
    }
    pub(crate) fn add_schema(&mut self, schema: Schema, direction: Direction) -> Result<()> {
        let (binders, body) = schema.binders();
        let (_, l, r) = body
            .equation()
            .map_err(|_| format!("{} is not an equation", schema.theorem.id))?;
        let pattern = if direction == Direction::Forward {
            l
        } else {
            r
        }
        .clone();
        self.rules.push(Rule {
            schema,
            direction,
            binders,
            pattern,
        });
        Ok(())
    }
    fn find(&self, ctx: &MatchContext<'_>, t: &Term, limit: usize) -> Result<Vec<Change>> {
        let mut found = vec![];
        if limit == 0 {
            return Ok(found);
        }
        match t {
            Term::App(f, x) => {
                for mut ch in self.find(ctx, f, limit)? {
                    ch.path.push(Edge::Fn);
                    ch.output = ch.output.app((**x).clone());
                    found.push(ch);
                }
                for mut ch in self.find(ctx, x, limit - found.len())? {
                    ch.path.push(Edge::Arg);
                    ch.output = (**f).clone().app(ch.output);
                    found.push(ch);
                }
            }
            Term::Lam(a, body) => {
                let mut vars = vec![a.clone()];
                vars.extend_from_slice(ctx.vars);
                let inner = MatchContext {
                    vars: &vars,
                    extra: ctx.extra + 1,
                    ..*ctx
                };
                for ch in self.find(&inner, body, limit)? {
                    found.push(Change {
                        path: vec![],
                        output: Term::lam(a.clone(), ch.output.clone()),
                        reason: Reason::UnderLambda(a.clone(), (**body).clone(), Box::new(ch)),
                    });
                }
            }
            _ => {}
        }
        for rule in &self.rules {
            if found.len() == limit {
                break;
            }
            if let Some(change) = rule.at(ctx, t)? {
                found.push(change);
            }
        }
        Ok(found)
    }

    pub(crate) fn choices(
        &self,
        params: usize,
        vars: &[Ty],
        t: &Term,
        limit: usize,
    ) -> Result<Vec<Change>> {
        self.find(
            &MatchContext {
                db: self.catalog,
                params,
                vars,
                extra: 0,
            },
            t,
            limit,
        )
    }

    /// Perform at most one rewrite. Useful for custom search strategies.
    pub fn once(
        &self,
        b: &mut Builder,
        scope: ScopeId,
        params: usize,
        vars: &[Ty],
        t: &Term,
    ) -> Result<Option<(Term, StepId)>> {
        self.catalog.infer(params, vars, t)?;
        Ok(self
            .choices(params, vars, t, 1)?
            .pop()
            .map(|ch| ch.emit(b, scope, t)))
    }

    /// Normalize a term and export evidence. Undo the whole attempt if the
    /// rewrite budget runs out, even if several steps already succeeded.
    pub fn simplify(
        &self,
        b: &mut Builder,
        scope: ScopeId,
        params: usize,
        vars: &[Ty],
        t: &Term,
    ) -> Result<Simplification> {
        self.catalog.infer(params, vars, t)?;
        let start = b.checkpoint();
        let mut term = t.clone();
        let mut proofs = vec![];
        loop {
            let mut changes = match self.choices(params, vars, &term, 1) {
                Err(e) => {
                    b.rollback(start);
                    return Err(e);
                }
                Ok(changes) => changes,
            };
            let Some(change) = changes.pop() else { break };
            if proofs.len() == self.fuel {
                b.rollback(start);
                return Err(format!(
                    "simplifier exhausted {} rewrites at {}",
                    self.fuel,
                    change.rule()
                ));
            }
            let (output, proof) = change.emit(b, scope, &term);
            proofs.push(proof);
            term = output;
        }
        let proof = match proofs.split_first() {
            None => b.step(scope, I::Refl(t.clone())),
            Some((&first, rest)) => chain(b, scope, first, rest.iter().copied()),
        };
        Ok(Simplification {
            term,
            proof,
            rewrites: proofs.len(),
        })
    }
}
