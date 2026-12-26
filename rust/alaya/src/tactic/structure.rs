use super::*;
use crate::matching::MatchContext;

impl Tactic {
    /// Apply a registered elimination theorem of shape
    /// ∀ P, case₁ P → ... → caseₙ P → ∀ x, P x.
    /// The library chooses the theorem and names, the caller proves each case.
    #[track_caller]
    pub fn induction_by(
        &mut self,
        theorem: &str,
        labels: &[&str],
        mut branch: impl FnMut(usize, &mut Self) -> ProofResult<()>,
    ) -> ProofResult<()> {
        self.open()?;
        let (a, body) = self.check(self.frame.goal.bind("Forall"))?;
        let motive = Term::lam(a.clone(), body.clone());
        self.attempt(|ctx| ctx.eliminate(theorem, vec![motive], None, labels, |i, p| branch(i, p)))
    }

    fn eliminate(
        &mut self,
        theorem: &str,
        args: Vec<Term>,
        subject: Option<Term>,
        labels: &[&str],
        mut branch: impl FnMut(usize, &mut Self) -> ProofResult<()>,
    ) -> ProofResult<()> {
        let schema = self.schema(theorem.into())?;
        let vars = self.frame.types();
        let ctx = MatchContext {
            db: &self.db,
            params: self.frame.params,
            vars: &vars,
            extra: 0,
        };
        let instance = self.check(schema.specialize(&ctx, args))?;
        let mut p = self.check(instance.statement.normal())?;
        let scope = self.frame.scope();
        let schema = instance.emit(&mut self.b, scope, &[]);
        let mut proof = self.b.step(scope, I::Beta(schema, BETA_FUEL));
        for (i, label) in labels.iter().enumerate() {
            let (_, case, rest) = self.check(p.binary_args("Imp"))?;
            let h = self.block(label, case.clone(), |c| branch(i, c))?;
            proof = self.b.step(scope, I::Apply(proof, h));
            p = rest.clone();
        }
        if let Some(x) = subject {
            p = self.check(p.specialize(std::slice::from_ref(&x)))?;
            proof = self.b.step(scope, I::Specialize(proof, vec![x]));
        }
        if p != self.frame.goal {
            if self.check(p.normal())? != self.check(self.frame.goal.normal())? {
                return Err(self.frame.error(format!(
                    "{theorem} produces {}, check the case list",
                    self.frame.display(&p)
                )));
            }
            proof = self
                .b
                .step(scope, I::Convert(self.frame.goal.clone(), proof, BETA_FUEL));
        }
        self.close(proof);
        Ok(())
    }

    /// Prove a local lemma with the enclosing declaration's type parameters.
    /// Its body is checked separately and the resulting node can be shared.
    #[track_caller]
    pub fn lemma(
        &mut self,
        statement: &crate::Theorem,
        body: impl FnOnce(&mut Self) -> ProofResult<()>,
    ) -> ProofResult<Fact> {
        self.open()?;
        if self.frame.params != statement.params {
            return Err(self
                .frame
                .error("local lemma must use the enclosing type parameters"));
        }
        // Check that the lemma has no implicit term variables.
        let ty = self.check(self.db.infer(statement.params, &[], &statement.statement))?;
        if ty != Ty::Prop {
            return Err(self.frame.error("a lemma must be a proposition"));
        }
        let h = self.block(&statement.id, statement.statement.clone(), body)?;
        Ok(self
            .frame
            .remember(&statement.id, statement.statement.clone(), h))
    }

    /// List induction on the next universally quantified variable. Remaining
    /// binders belong to the motive, so the induction hypothesis is general.
    #[track_caller]
    pub fn induction(
        &mut self,
        nil: impl FnOnce(&mut Self) -> ProofResult<()>,
        cons: impl FnOnce(&mut Self, Local, Local, Fact) -> ProofResult<()>,
    ) -> ProofResult<()> {
        let (mut nil, mut cons) = (Some(nil), Some(cons));
        self.induction_by("List.induction", &["Nil", "Cons"], |i, p| {
            if i == 0 {
                nil.take().unwrap()(p)
            } else {
                let x = p.intro_named("x")?;
                let tail = p.intro_named("tail")?;
                let ih = p.assume_named("ih")?;
                cons.take().unwrap()(p, x, tail, ih)
            }
        })
    }

    /// Case analysis on a symbolic boolean. Both blocks must finish.
    #[track_caller]
    pub fn cases(
        &mut self,
        subject: impl Into<Expr>,
        yes: impl FnOnce(&mut Self) -> ProofResult<()>,
        no: impl FnOnce(&mut Self) -> ProofResult<()>,
    ) -> ProofResult<()> {
        self.open()?;
        let x = self.check(
            self.frame
                .lower(&self.db, subject.into(), Some(&Ty::bool())),
        )?;
        let body = self.check(abstract_over(&self.frame.goal, &x, 0))?;
        let (mut yes, mut no) = (Some(yes), Some(no));
        self.attempt(|c| {
            c.eliminate(
                "Bool.induction",
                vec![Term::lam(Ty::bool(), body)],
                Some(x),
                &["true", "false"],
                |i, p| {
                    if i == 0 {
                        yes.take().unwrap()(p)
                    } else {
                        no.take().unwrap()(p)
                    }
                },
            )
        })
    }

    /// Case analysis via a library covering theorem. The theorem must yield
    /// (P → goal) → (Q → goal) → goal after specializing its arguments.
    #[track_caller]
    pub fn split_by(
        &mut self,
        theorem: &str,
        args: impl IntoIterator<Item = impl Into<Expr>>,
        yes: impl FnOnce(&mut Self, Fact) -> ProofResult<()>,
        no: impl FnOnce(&mut Self, Fact) -> ProofResult<()>,
    ) -> ProofResult<()> {
        self.open()?;
        let mut values = vec![];
        for arg in args {
            values.push(self.check(self.frame.lower(&self.db, arg.into(), None))?);
        }
        values.push(self.frame.goal.clone());
        let (mut yes, mut no) = (Some(yes), Some(no));
        self.attempt(|p| {
            p.eliminate(theorem, values, None, &["then", "else"], |i, p| {
                let h = p.assume_named("condition")?;
                if i == 0 {
                    yes.take().unwrap()(p, h)
                } else {
                    no.take().unwrap()(p, h)
                }
            })
        })
    }

    /// Use an existential locally. The parent goal is fixed before the witness
    /// is introduced, so a fresh witness cannot escape its branch.
    #[track_caller]
    pub fn obtain(
        &mut self,
        exists: Fact,
        name: &str,
        body: impl FnOnce(&mut Self, Local, Fact) -> ProofResult<()>,
    ) -> ProofResult<()> {
        self.open()?;
        let (p, h) = self.get(exists)?;
        let (ty, predicate) = self.check(p.bind("Exists"))?;
        let result = self.frame.goal.clone();
        let case = Term::all(
            ty.clone(),
            Term::imp(predicate.clone(), self.check(result.shift(1))?),
        );
        let sub = self.block("witness", case, |ctx| {
            let x = ctx.intro_named(name)?;
            let hx = ctx.assume_named(&format!("h{name}"))?;
            body(ctx, x, hx)
        })?;
        let proof = self
            .b
            .step(self.frame.scope(), I::CasesExists(h, sub, result));
        self.close(proof);
        Ok(())
    }

    /// Check both endpoints against the enclosing goal. Every intermediate
    /// equality is a nested proof with its own diagnostics and dependencies.
    #[track_caller]
    pub fn calc(
        &mut self,
        start: impl Into<Expr>,
        steps: impl FnOnce(&mut Calc<'_>) -> ProofResult<()>,
    ) -> ProofResult<()> {
        self.open()?;
        let (a, l, r) = self.check(self.frame.goal.equation())?;
        let first = self.check(self.frame.lower(&self.db, start.into(), Some(a)))?;
        if *l != first {
            return Err(self.frame.error(format!(
                "calculation starts at {}, expected {}",
                self.frame.display(&first),
                self.frame.display(l)
            )));
        }
        let (ty, last) = (a.clone(), r.clone());
        self.attempt(|p| {
            let mut c = Calc {
                ctx: p,
                ty,
                current: first,
                proofs: vec![],
            };
            steps(&mut c)?;
            if c.current != last {
                return Err(c.ctx.frame.error(format!(
                    "calculation ends at {}, expected {}",
                    c.ctx.frame.display(&c.current),
                    c.ctx.frame.display(&last)
                )));
            }
            let scope = c.ctx.frame.scope();
            let Some((&first, rest)) = c.proofs.split_first() else {
                return c.ctx.refl();
            };
            let h = chain(&mut c.ctx.b, scope, first, rest.iter().copied());
            c.ctx.close(h);
            Ok(())
        })
    }
}

/// A chain of equality obligations. Each line can use a different proof style.
pub struct Calc<'a> {
    ctx: &'a mut Tactic,
    ty: Ty,
    current: Term,
    proofs: Vec<StepId>,
}

impl Calc<'_> {
    #[track_caller]
    pub fn step(
        &mut self,
        next: impl Into<Expr>,
        proof: impl FnOnce(&mut Tactic) -> ProofResult<()>,
    ) -> ProofResult<()> {
        let rhs = self.ctx.check(self.ctx.frame.lower(
            &self.ctx.db,
            next.into(),
            Some(&self.ty),
        ))?;
        let goal = Term::eq(self.ty.clone(), self.current.clone(), rhs.clone());
        let h = self.ctx.block(
            &format!("calculation line {}", self.proofs.len() + 1),
            goal,
            proof,
        )?;
        self.current = rhs;
        self.proofs.push(h);
        Ok(())
    }
    #[track_caller]
    pub fn by<'a>(&mut self, next: impl Into<Expr>, rule: impl Into<Rule<'a>>) -> ProofResult<()> {
        self.step(next, |p| p.using([rule.into()]))
    }
    #[track_caller]
    pub fn to(&mut self, next: impl Into<Expr>) -> ProofResult<()> {
        self.step(next, Tactic::auto)
    }
}

// Abstract the selected expression even when it occurs below another binder.
fn abstract_over(t: &Term, x: &Term, depth: usize) -> Result<Term> {
    if *t == x.shift(depth)? {
        return Ok(Term::Var(depth));
    }
    Ok(match t {
        Term::Var(i) if *i >= depth => Term::Var(*i + 1),
        Term::Var(_) | Term::Const(..) => t.clone(),
        Term::App(f, a) => abstract_over(f, x, depth)?.app(abstract_over(a, x, depth)?),
        Term::Lam(a, b) => Term::lam(a.clone(), abstract_over(b, x, depth + 1)?),
    })
}
