//! Proof elaboration. Contexts, subgoals and search live in this crate.
//! Only a forward derivation with explicit indices crosses the wire.
mod display;
mod search;
mod structure;
use alaya_ir::{BETA_FUEL, Expr, Local};
pub use display::*;
pub use search::*;
pub use structure::Calc;
/// A handle to a hypothesis or an intermediate proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Fact(u64);

use crate::{
    Builder, Catalog, Certificate, Claim, Inference as I, ROOT, Result, ScopeId, StepId, Term, Ty,
};
use std::sync::atomic::{AtomicU64, Ordering};

fn fresh() -> u64 {
    static NEXT: AtomicU64 = AtomicU64::new(1);
    NEXT.fetch_add(1, Ordering::Relaxed)
}

fn unique_name<'a>(base: &str, names: impl Iterator<Item = &'a str>) -> String {
    let used: Vec<_> = names.collect();
    if !used.contains(&base) {
        return base.to_owned();
    }
    for i in 1.. {
        let name = format!("{base}{i}");
        if !used.contains(&name.as_str()) {
            return name;
        }
    }
    unreachable!()
}

#[derive(Clone)]
struct Variable {
    id: Local,
    name: String,
    ty: Ty,
}
#[derive(Clone)]
struct Known {
    id: Fact,
    name: String,
    statement: Term,
    step: StepId,
    level: usize,
}

#[derive(Clone)]
enum Pending {
    Intro(ScopeId),
    Witness(Term, Term),
    Unfold(String, Term),
    Apply(StepId),
    Transport(StepId),
    Convert(Term),
}

#[derive(Clone)]
struct Frame {
    params: usize,
    scopes: Vec<ScopeId>,
    vars: Vec<Variable>,
    facts: Vec<Known>,
    goal: Term,
    pending: Vec<Pending>,
    closed: Option<StepId>,
    branches: Vec<String>,
    notes: Vec<String>,
}

impl Frame {
    fn lower(&self, db: &Catalog, expr: Expr, expected: Option<&Ty>) -> Result<Term> {
        expr.lower(
            db,
            self.params,
            self.vars.iter().rev().map(|v| (v.id, v.ty.clone())),
            expected,
        )
    }

    fn scope(&self) -> ScopeId {
        *self.scopes.last().unwrap()
    }
    fn name(&self, hint: &str) -> String {
        unique_name(
            hint,
            self.vars
                .iter()
                .map(|v| v.name.as_str())
                .chain(self.facts.iter().map(|h| h.name.as_str())),
        )
    }
    fn types(&self) -> Vec<Ty> {
        self.vars.iter().map(|v| v.ty.clone()).collect()
    }
    fn remember(&mut self, hint: &str, statement: Term, step: StepId) -> Fact {
        let id = Fact(fresh());
        self.facts.push(Known {
            id,
            name: self.name(hint),
            statement,
            step,
            level: self.scopes.len(),
        });
        id
    }
}

/// An author-facing proof context. Locals and facts are opaque, stable handles.
/// Each nested proof must close its own goal before it can return to its parent.
pub struct Tactic {
    db: Catalog,
    claim: Claim,
    b: Builder,
    frame: Frame,
}

/// Run a proof program and export just the certificate.
#[track_caller]
pub fn prove(
    db: &Catalog,
    claim: &Claim,
    proof: impl FnOnce(&mut Tactic) -> ProofResult<()>,
) -> ProofResult<Certificate> {
    let mut ctx = Tactic::with_catalog(db, claim)?;
    proof(&mut ctx)?;
    ctx.finish()
}

impl Tactic {
    #[track_caller]
    pub fn new(claim: &Claim) -> ProofResult<Self> {
        Self::with_catalog(&Catalog::standard(), claim)
    }

    #[track_caller]
    pub fn with_catalog(db: &Catalog, claim: &Claim) -> ProofResult<Self> {
        let mut t = Self {
            db: db.clone(),
            claim: claim.clone(),
            b: Builder::default(),
            frame: Frame {
                params: claim.params,
                scopes: vec![ROOT],
                vars: vec![],
                facts: vec![],
                goal: claim.target.clone(),
                pending: vec![],
                closed: None,
                branches: vec![claim.name.clone()],
                notes: vec![],
            },
        };
        for d in &claim.definitions {
            if let Err(e) = t.db.declare(d) {
                return Err(t.frame.error(e));
            }
        }
        for a in claim.vars.iter().rev() {
            t.check(t.db.check_type(claim.params, a))?;
            let name = t.frame.name("x");
            t.frame.vars.insert(
                0,
                Variable {
                    id: Local::fresh(),
                    name,
                    ty: a.clone(),
                },
            );
        }
        for (i, p) in claim.hypotheses.iter().enumerate().rev() {
            t.proposition(p)?;
            let step = t.b.step(ROOT, I::Hyp(i));
            t.frame.remember("h", p.clone(), step);
        }
        t.proposition(&claim.target)?;
        Ok(t)
    }

    #[track_caller]
    fn check<T>(&self, r: Result<T>) -> ProofResult<T> {
        match r {
            Ok(x) => Ok(x),
            Err(e) => Err(self.frame.error(e)),
        }
    }
    #[track_caller]
    fn proposition(&self, t: &Term) -> ProofResult<()> {
        let ty = self.check(self.db.infer(self.frame.params, &self.frame.types(), t))?;
        if ty != Ty::Prop {
            return Err(self
                .frame
                .error(format!("expected a proposition, found {ty}")));
        }
        Ok(())
    }
    #[track_caller]
    fn open(&self) -> ProofResult<()> {
        if self.frame.closed.is_some() {
            return Err(self.frame.error("this goal is already closed"));
        }
        Ok(())
    }

    pub fn goal(&self) -> String {
        self.frame.display(&self.frame.goal)
    }
    pub fn locals(&self) -> impl Iterator<Item = (Local, &str, &Ty)> {
        self.frame
            .vars
            .iter()
            .rev()
            .map(|v| (v.id, v.name.as_str(), &v.ty))
    }
    pub fn facts(&self) -> impl Iterator<Item = (Fact, &str, String)> {
        self.frame
            .facts
            .iter()
            .map(|h| (h.id, h.name.as_str(), self.frame.display(&h.statement)))
    }
    #[track_caller]
    pub fn type_of(&self, x: impl Into<Expr>) -> ProofResult<Ty> {
        let t = self.check(self.frame.lower(&self.db, x.into(), None))?;
        self.check(self.db.infer(self.frame.params, &self.frame.types(), &t))
    }
    #[track_caller]
    pub fn intro(&mut self) -> ProofResult<Local> {
        self.intro_named("x")
    }
    #[track_caller]
    pub fn intro_named(&mut self, hint: &str) -> ProofResult<Local> {
        self.open()?;
        let (ty, p) = self.check(self.frame.goal.bind("Forall"))?;
        let scope = self.frame.scope();
        let id = Local::fresh();
        let name = self.frame.name(hint);
        for fact in &mut self.frame.facts {
            // Previously checked variables can always be shifted by one.
            fact.statement = fact.statement.shift(1).expect("checked variable index");
        }
        self.frame.vars.insert(
            0,
            Variable {
                id,
                name,
                ty: ty.clone(),
            },
        );
        self.frame.scopes.push(self.b.variable(scope, ty.clone()));
        self.frame.pending.push(Pending::Intro(scope));
        self.frame.goal = p.clone();
        Ok(id)
    }

    #[track_caller]
    pub fn assume(&mut self) -> ProofResult<Fact> {
        self.assume_named("h")
    }
    #[track_caller]
    pub fn assume_named(&mut self, hint: &str) -> ProofResult<Fact> {
        self.open()?;
        let (_, h, p) = self.check(self.frame.goal.binary_args("Imp"))?;
        let h = h.clone();
        let scope = self.frame.scope();
        let child = self.b.assume(scope, h.clone());
        self.frame.scopes.push(child);
        self.frame.pending.push(Pending::Intro(scope));
        self.frame.goal = p.clone();
        Ok(self.frame.remember(hint, h, self.b.step(child, I::Hyp(0))))
    }

    #[track_caller]
    pub fn exists(&mut self, x: impl Into<Expr>) -> ProofResult<()> {
        self.open()?;
        let (a, p) = self.check(self.frame.goal.bind("Exists"))?;
        let x = self.check(self.frame.lower(&self.db, x.into(), Some(a)))?;
        let new = self.check(p.open(&x))?;
        self.frame
            .notes
            .push(format!("Selected witness {}", self.frame.display(&x)));
        self.frame.pending.push(Pending::Witness(
            std::mem::replace(&mut self.frame.goal, new),
            x,
        ));
        Ok(())
    }

    #[track_caller]
    pub fn unfold(&mut self, name: &str) -> ProofResult<()> {
        self.open()?;
        let Some(f) = self.claim.definitions.iter().find(|f| f.id == name) else {
            return Err(self.frame.error(format!("unknown definition {name}")));
        };
        let new = self.check(f.unfold(&self.frame.goal).and_then(|x| x.normal()))?;
        self.frame.pending.push(Pending::Unfold(
            f.id.clone(),
            std::mem::replace(&mut self.frame.goal, new),
        ));
        Ok(())
    }

    fn close(&mut self, mut proof: StepId) {
        let mut scope = self.frame.scope();
        for p in self.frame.pending.drain(..).rev() {
            let rule = match p {
                Pending::Intro(parent) => {
                    scope = parent;
                    I::Intro(proof)
                }
                Pending::Witness(p, x) => I::Witness(p, x, proof),
                Pending::Apply(h) => I::Apply(h, proof),
                Pending::Transport(h) => I::Transport(h, proof),
                Pending::Convert(p) => I::Convert(p, proof, BETA_FUEL),
                Pending::Unfold(id, p) => I::Unfold(id, p, proof),
            };
            proof = self.b.step(scope, rule);
        }
        self.frame.closed = Some(proof);
    }

    #[track_caller]
    pub fn refl(&mut self) -> ProofResult<()> {
        self.open()?;
        self.beta()?;
        let (_, l, r) = self.check(self.frame.goal.equation())?;
        if l != r {
            return Err(self
                .frame
                .error("cannot close by reflexivity because the two sides differ"));
        }
        let h = self.b.step(self.frame.scope(), I::Refl(l.clone()));
        self.close(h);
        Ok(())
    }

    // Retrieve a fact in the present scope, transporting it through each
    // intervening binder. Memoize the result only in this branch.
    #[track_caller]
    fn get(&mut self, id: Fact) -> ProofResult<(Term, StepId)> {
        let Some(h) = self.frame.facts.iter_mut().find(|h| h.id == id) else {
            return Err(self.frame.error("fact is not in scope"));
        };
        for &scope in &self.frame.scopes[h.level..] {
            h.step = self.b.step(scope, I::Weaken(h.step));
        }
        h.level = self.frame.scopes.len();
        Ok((h.statement.clone(), h.step))
    }

    #[track_caller]
    pub fn assumption(&mut self) -> ProofResult<()> {
        self.open()?;
        let Some(h) = self
            .frame
            .facts
            .iter()
            .rev()
            .find(|h| h.statement == self.frame.goal)
        else {
            return Err(self.frame.error("no local assumption matches this goal"));
        };
        let (_, step) = self.get(h.id)?;
        self.close(step);
        Ok(())
    }

    /// A failed strategy is transactional. No leaked scopes, bindings or
    /// unused proof nodes can affect the next attempt.
    pub fn attempt<T>(&mut self, f: impl FnOnce(&mut Self) -> ProofResult<T>) -> ProofResult<T> {
        let saved = self.frame.clone();
        let start = self.b.checkpoint();
        let out = f(self);
        if out.is_err() {
            self.frame = saved;
            self.b.rollback(start);
        }
        out
    }

    #[track_caller]
    fn block(
        &mut self,
        label: &str,
        goal: Term,
        f: impl FnOnce(&mut Self) -> ProofResult<()>,
    ) -> ProofResult<StepId> {
        let outer = self.frame.clone();
        let start = self.b.checkpoint();
        self.frame.goal = goal;
        self.frame.pending.clear();
        self.frame.branches.push(label.to_owned());
        let result = match f(self) {
            Err(e) => Err(e),
            Ok(()) => match self.frame.closed {
                Some(h) => Ok(h),
                None => Err(self.frame.error("unfinished proof block")),
            },
        };
        self.frame = outer;
        if result.is_err() {
            self.b.rollback(start);
        }
        result
    }

    /// Establish a named intermediate proposition in a nested proof block.
    #[track_caller]
    pub fn have(
        &mut self,
        name: &str,
        statement: impl Into<Expr>,
        proof: impl FnOnce(&mut Self) -> ProofResult<()>,
    ) -> ProofResult<Fact> {
        self.open()?;
        let p = self.check(
            self.frame
                .lower(&self.db, statement.into(), Some(&Ty::Prop)),
        )?;
        let step = self.block(name, p.clone(), proof)?;
        Ok(self.frame.remember(name, p, step))
    }

    /// State the expected goal explicitly so changes fail at the assertion.
    #[track_caller]
    pub fn show(
        &mut self,
        statement: impl Into<Expr>,
        proof: impl FnOnce(&mut Self) -> ProofResult<()>,
    ) -> ProofResult<()> {
        self.open()?;
        let p = self.check(
            self.frame
                .lower(&self.db, statement.into(), Some(&Ty::Prop)),
        )?;
        if p != self.frame.goal {
            return Err(self
                .frame
                .error(format!("expected to show {}", self.frame.display(&p))));
        }
        let step = self.block("show", p, proof)?;
        self.close(step);
        Ok(())
    }

    #[track_caller]
    pub fn both(
        &mut self,
        left: impl FnOnce(&mut Self) -> ProofResult<()>,
        right: impl FnOnce(&mut Self) -> ProofResult<()>,
    ) -> ProofResult<()> {
        self.open()?;
        let (_, p, q) = self.check(self.frame.goal.binary_args("And"))?;
        let (p, q) = (p.clone(), q.clone());
        self.attempt(|ctx| {
            let l = ctx.block("left", p, left)?;
            let r = ctx.block("right", q, right)?;
            let h = ctx.b.step(ctx.frame.scope(), I::Pair(l, r));
            ctx.close(h);
            Ok(())
        })
    }

    #[track_caller]
    pub fn finish(self) -> ProofResult<Certificate> {
        let Some(step) = self.frame.closed else {
            return Err(self.frame.error("unfinished proof"));
        };
        Ok(self.b.finish(step))
    }
}

/// Compose equality proofs in order. The checker verifies every intermediate endpoint.
pub fn chain(
    builder: &mut Builder,
    scope: ScopeId,
    first: StepId,
    rest: impl IntoIterator<Item = StepId>,
) -> StepId {
    // A balanced tree keeps the kernel proof depth logarithmic in long chains.
    fn join(b: &mut Builder, scope: ScopeId, ids: &[StepId]) -> StepId {
        if ids.len() == 1 {
            return ids[0];
        }
        let (l, r) = ids.split_at(ids.len() / 2);
        let left = join(b, scope, l);
        let right = join(b, scope, r);
        b.step(scope, I::Trans(left, right))
    }
    let ids: Vec<_> = std::iter::once(first).chain(rest).collect();
    join(builder, scope, &ids)
}
