use super::*;
mod equality;
use crate::{
    Direction, Simplifier,
    matching::{Instance, MatchContext, Matched, Schema},
};

#[derive(Clone, Copy, Debug)]
enum Source<'a> {
    Library(&'a str),
    Local(Fact),
}

/// A proof author chooses the dependency. Occurrence selection, type
/// instantiation, specialization and transport remain elaborator work.
#[derive(Clone, Copy, Debug)]
pub struct Rule<'a> {
    source: Source<'a>,
    direction: Direction,
}

impl<'a> Rule<'a> {
    pub const fn named(name: &'a str) -> Self {
        Self {
            source: Source::Library(name),
            direction: Direction::Forward,
        }
    }
}

impl<'a> From<&'a str> for Rule<'a> {
    fn from(id: &'a str) -> Self {
        Self::named(id)
    }
}
impl From<Fact> for Rule<'_> {
    fn from(h: Fact) -> Self {
        Self {
            source: Source::Local(h),
            direction: Direction::Forward,
        }
    }
}
pub fn rev<'a>(r: impl Into<Rule<'a>>) -> Rule<'a> {
    let mut out = r.into();
    out.direction = match out.direction {
        Direction::Forward => Direction::Backward,
        Direction::Backward => Direction::Forward,
    };
    out
}

impl Tactic {
    #[track_caller]
    pub(super) fn schema(&mut self, r: Rule<'_>) -> ProofResult<Schema> {
        match r.source {
            Source::Library(id) => {
                if !self.claim.allowed.iter().any(|k| k == id) {
                    return Err(self
                        .frame
                        .error(format!("theorem {id} is not allowed by this claim")));
                }
                Ok(Schema::global(self.check(self.db.theorem(id))?))
            }
            Source::Local(id) => {
                let (statement, h) = self.get(id)?;
                let name = self
                    .frame
                    .facts
                    .iter()
                    .find(|x| x.id == id)
                    .unwrap()
                    .name
                    .clone();
                Ok(Schema::local(name, statement, h))
            }
        }
    }

    /// The tool API can inspect syntax or stay at the level of displayed goals.
    pub fn raw_goal(&self) -> &Term {
        &self.frame.goal
    }

    #[track_caller]
    pub fn beta(&mut self) -> ProofResult<()> {
        self.open()?;
        let p = self.check(self.frame.goal.normal())?;
        if p != self.frame.goal {
            let old = std::mem::replace(&mut self.frame.goal, p);
            self.frame.pending.push(Pending::Convert(old));
        }
        Ok(())
    }

    /// A forward lemma call. Explicit arguments can disambiguate a match.
    #[track_caller]
    pub fn invoke<'a>(
        &mut self,
        name: &str,
        r: impl Into<Rule<'a>>,
        args: impl IntoIterator<Item = impl Into<Expr>>,
    ) -> ProofResult<Fact> {
        self.open()?;
        let r = r.into();
        let s = self.schema(r)?;
        let vars = self.frame.types();
        let ctx = MatchContext {
            db: &self.db,
            params: self.frame.params,
            vars: &vars,
            extra: 0,
        };
        let mut terms = vec![];
        let (doms, _) = s.binders();
        for (i, x) in args.into_iter().enumerate() {
            let ty = if s.local.is_some() || s.theorem.params == 0 {
                doms.get(i)
            } else {
                None
            };
            terms.push(self.check(self.frame.lower(&self.db, x.into(), ty))?);
        }
        let inst = self.check(s.specialize(&ctx, terms))?;
        let statement = inst.statement.clone();
        let scope = self.frame.scope();
        let mut step = inst.emit(&mut self.b, scope, &[]);
        let mut p = self.check(statement.normal())?;
        if p != statement {
            step = self.b.step(scope, I::Beta(step, BETA_FUEL));
        }
        if r.direction == Direction::Backward {
            let (a, l, r) = self.check(p.equation())?;
            p = Term::eq(a.clone(), r.clone(), l.clone());
            step = self.b.step(scope, I::Symm(step));
        }
        Ok(self.frame.remember(name, p, step))
    }

    #[track_caller]
    fn match_goal(&self, s: &Schema, implies: bool) -> ProofResult<(Instance, Option<Term>)> {
        let vars = self.frame.types();
        let ctx = MatchContext {
            db: &self.db,
            params: self.frame.params,
            vars: &vars,
            extra: 0,
        };
        let mut doms = vec![];
        let mut pattern = &s.theorem.statement;
        let mut missing = None;
        loop {
            let mut targets = vec![(pattern, false)];
            if implies && let Ok((_, _, q)) = pattern.binary_args("Imp") {
                targets.push((q, true));
            }
            for (target, needs_premise) in targets {
                match self.check(s.match_at(&ctx, &doms, target, &self.frame.goal))? {
                    Matched::Found(i) => {
                        if needs_premise {
                            let (_, p, q) = self.check(i.statement.binary_args("Imp"))?;
                            if q == &self.frame.goal {
                                let p = p.clone();
                                return Ok((i, Some(p)));
                            }
                        } else if i.statement == self.frame.goal {
                            return Ok((i, None));
                        }
                    }
                    Matched::Missing(m) => missing = Some(m),
                    Matched::Mismatch => {}
                }
            }
            let Ok((dom, p)) = pattern.bind("Forall") else {
                break;
            };
            doms.push(dom.clone());
            pattern = p;
        }
        let name = &s.theorem.id;
        let reason = if let Some(x) = missing {
            format!("cannot infer {x} of {name} from the goal, supply it with invoke")
        } else {
            format!(
                "{name} does not match the goal\n  {}",
                self.frame.display(&s.theorem.statement)
            )
        };
        Err(self.frame.error(reason))
    }

    #[track_caller]
    fn use_rule(&mut self, r: Rule<'_>, implies: bool) -> ProofResult<()> {
        self.open()?;
        let s = self.schema(r)?;
        if r.direction == Direction::Backward {
            return Err(self
                .frame
                .error("use a reversed rule in a rewrite or a calculation"));
        }
        let (i, premise) = self.match_goal(&s, implies)?;
        let h = i.emit(&mut self.b, self.frame.scope(), &[]);
        if let Some(p) = premise {
            self.frame.goal = p;
            self.frame.pending.push(Pending::Apply(h));
        } else {
            self.close(h);
        }
        Ok(())
    }

    #[track_caller]
    pub fn exact<'a>(&mut self, rule: impl Into<Rule<'a>>) -> ProofResult<()> {
        self.use_rule(rule.into(), false)
    }
    #[track_caller]
    pub fn apply<'a>(&mut self, rule: impl Into<Rule<'a>>) -> ProofResult<()> {
        self.use_rule(rule.into(), true)
    }
    pub fn is_closed(&self) -> bool {
        self.frame.closed.is_some()
    }

    #[track_caller]
    fn equations<'a>(
        &mut self,
        rules: impl IntoIterator<Item = Rule<'a>>,
        strict: bool,
    ) -> ProofResult<Vec<(Schema, Direction)>> {
        let mut out = vec![];
        for r in rules {
            let schema = self.schema(r)?;
            if schema.binders().1.equation().is_ok() {
                out.push((schema, r.direction));
            } else if strict {
                return Err(self
                    .frame
                    .error(format!("{} is not an equation", schema.theorem.id)));
            }
        }
        Ok(out)
    }

    /// Return all possible next goals. Inspection emits no evidence.
    #[track_caller]
    pub fn candidates<'a>(&mut self, r: impl Into<Rule<'a>>) -> ProofResult<Vec<String>> {
        let saved = self.frame.clone();
        let start = self.b.checkpoint();
        let options = self.options(r.into());
        self.frame = saved;
        self.b.rollback(start);
        Ok(options?
            .iter()
            .map(|ch| self.frame.display(&ch.output))
            .collect())
    }

    #[track_caller]
    fn options(&mut self, r: Rule<'_>) -> ProofResult<Vec<crate::simplify::Change>> {
        self.open()?;
        let s = self.schema(r)?;
        let mut sim = Simplifier::new(&self.db);
        self.check(sim.add_schema(s, r.direction))?;
        self.check(sim.choices(
            self.frame.params,
            &self.frame.types(),
            &self.frame.goal,
            usize::MAX,
        ))
    }

    /// Select by the order displayed in candidates, counting from one.
    #[track_caller]
    pub fn rewrite_nth<'a>(
        &mut self,
        r: impl Into<Rule<'a>>,
        occurrence: usize,
    ) -> ProofResult<()> {
        let options = self.options(r.into())?;
        if occurrence == 0 || occurrence > options.len() {
            return Err(self.frame.error(format!(
                "rewrite has {} candidate locations, requested {occurrence}",
                options.len()
            )));
        }
        let change = options.into_iter().nth(occurrence - 1).unwrap();
        let (new, h) = change.emit(&mut self.b, self.frame.scope(), &self.frame.goal);
        self.frame.goal = new;
        self.frame.pending.push(Pending::Transport(h));
        self.beta()
    }

    #[track_caller]
    pub fn rewrite<'a>(&mut self, r: impl Into<Rule<'a>>) -> ProofResult<()> {
        self.rewrite_nth(r, 1)
    }

    /// Normalize only with the explicitly selected equations.
    #[track_caller]
    pub fn simplify<'a>(
        &mut self,
        rules: impl IntoIterator<Item = impl Into<Rule<'a>>>,
    ) -> ProofResult<usize> {
        self.open()?;
        let equations = self.equations(rules.into_iter().map(Into::into), true)?;
        self.reduce_with(&equations)
    }

    #[track_caller]
    fn reduce_with(&mut self, equations: &[(Schema, Direction)]) -> ProofResult<usize> {
        let mut sim = Simplifier::new(&self.db);
        for (s, d) in equations {
            self.check(sim.add_schema(s.clone(), *d))?;
        }
        let result = sim.simplify(
            &mut self.b,
            self.frame.scope(),
            self.frame.params,
            &self.frame.types(),
            &self.frame.goal,
        );
        let out = self.check(result)?;
        if out.rewrites > 0 {
            self.frame.pending.push(Pending::Transport(out.proof));
            self.frame.goal = out.term;
        }
        self.beta()?;
        Ok(out.rewrites)
    }

    #[track_caller]
    pub fn simp<'a>(
        &mut self,
        rules: impl IntoIterator<Item = impl Into<Rule<'a>>>,
    ) -> ProofResult<()> {
        self.simplify(rules)?;
        self.refl()
    }
}

impl Tactic {
    /// Solve using only the selected direct dependencies. A user's current
    /// assumptions are not implicitly added to an explicit selection.
    #[track_caller]
    pub fn using<'a>(
        &mut self,
        selected: impl IntoIterator<Item = impl Into<Rule<'a>>>,
    ) -> ProofResult<()> {
        self.open()?;
        let rules: Vec<Rule<'a>> = selected.into_iter().map(Into::into).collect();
        let site = std::panic::Location::caller();
        self.attempt(|ctx| {
            ctx.beta()?;
            let mut available = vec![];
            for r in &rules {
                available.push((ctx.schema(*r)?, r.direction));
            }
            if ctx.try_close(&available, 8)? {
                return Ok(());
            }
            let names = available
                .iter()
                .map(|(s, _)| s.theorem.id.as_str())
                .collect::<Vec<_>>()
                .join(", ");
            Err(ctx
                .frame
                .error(format!("could not fill this step using [{names}]")))
        })
        .map_err(|mut e| {
            e.0.location = site;
            e
        })
    }

    fn try_close(&mut self, available: &[(Schema, Direction)], depth: usize) -> ProofResult<bool> {
        if let Ok((_, l, r)) = self.frame.goal.equation()
            && l == r
        {
            self.refl()?;
            return Ok(true);
        }
        for (s, d) in available {
            if *d == Direction::Forward
                && let Ok((i, None)) = self.match_goal(s, false)
            {
                let h = i.emit(&mut self.b, self.frame.scope(), &[]);
                self.close(h);
                return Ok(true);
            }
        }
        let equations: Vec<_> = available
            .iter()
            .filter(|(s, _)| s.binders().1.equation().is_ok())
            .cloned()
            .collect();
        if !equations.is_empty() && self.equality_search(&equations)? {
            return Ok(true);
        }
        if depth == 0 {
            return Ok(false);
        }
        for (s, d) in available {
            if *d == Direction::Forward
                && let Ok((i, Some(p))) = self.match_goal(s, true)
                && p != self.frame.goal
            {
                let saved = self.frame.clone();
                let start = self.b.checkpoint();
                let h = i.emit(&mut self.b, self.frame.scope(), &[]);
                self.frame.pending.push(Pending::Apply(h));
                self.frame.goal = p;
                if self.try_close(available, depth - 1)? {
                    return Ok(true);
                }
                self.frame = saved;
                self.b.rollback(start);
            }
        }
        Ok(false)
    }

    /// Default automation is bounded. It has access only to the current
    /// claim's allowlist and the facts visible in the present block.
    #[track_caller]
    pub fn auto(&mut self) -> ProofResult<()> {
        if self.frame.goal.binary_args("And").is_ok() {
            return self.both(|p| p.auto(), |p| p.auto());
        }
        let ids = self.claim.allowed.clone();
        let mut rules: Vec<Rule<'_>> = self.frame.facts.iter().rev().map(|h| h.id.into()).collect();
        rules.extend(ids.iter().map(|id| Rule::named(id)));
        self.using(rules)
    }

    /// Equality closure using only local facts, including beneath applications.
    #[track_caller]
    pub fn congr(&mut self) -> ProofResult<()> {
        self.check(self.frame.goal.equation())?;
        let facts: Vec<_> = self.frame.facts.iter().map(|h| h.id).collect();
        self.using(facts)
    }
}

impl Tactic {
    /// Use a theorem as a forward proof statement. Every premise is proved
    /// locally before the postcondition is added to the outer context.
    #[track_caller]
    pub fn derive<'a>(
        &mut self,
        name: &str,
        rule: impl Into<Rule<'a>>,
        args: impl IntoIterator<Item = impl Into<Expr>>,
    ) -> ProofResult<Fact> {
        self.attempt(|p| {
            let fact = p.invoke(name, rule, args)?;
            let (mut statement, mut proof) = p.get(fact)?;
            p.frame.facts.pop();
            while let Ok((_, pre, post)) = statement.binary_args("Imp") {
                let h = p.block(&format!("premise of {name}"), pre.clone(), |p| p.auto())?;
                proof = p.b.step(p.frame.scope(), I::Apply(proof, h));
                statement = post.clone();
            }
            Ok(p.frame.remember(name, statement, proof))
        })
    }

    /// Expose a top-level existential through transparent definitions.
    /// An opaque head requires an explicit call to `unfold`.
    #[track_caller]
    pub fn witness(&mut self, value: impl Into<Expr>) -> ProofResult<()> {
        while self.frame.goal.bind("Exists").is_err() {
            let mut head = &self.frame.goal;
            while let Term::App(f, _) = head {
                head = f;
            }
            let Term::Const(name, _) = head else {
                return Err(self
                    .frame
                    .error("expected an existential goal or a definition of one"));
            };
            if self
                .claim
                .definitions
                .iter()
                .any(|d| d.id == *name && d.transparency == crate::Transparency::Opaque)
            {
                return Err(self.frame.error(format!(
                    "{name} is opaque, use unfold explicitly before choosing a witness"
                )));
            }
            let id = name.clone();
            self.unfold(&id)?;
        }
        self.exists(value)
    }
}
