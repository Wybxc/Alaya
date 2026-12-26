use crate::{
    Builder, Certificate, Claim, Definition, Inference, ROOT, Result, ScopeId, StepId, Term,
};

/// A backward-facing interface for writing proof programs. The frames below
/// belong to the Rust client. Only the resulting forward derivation is sent.
pub struct Tactic {
    builder: Builder,
    scope: ScopeId,
    goal: Term,
    pending: Vec<Pending>,
}

enum Pending {
    Intro(ScopeId),
    Witness(Term, Term),
    Unfold(String, Term),
}

impl Tactic {
    pub fn new(c: &Claim) -> Self {
        Self {
            builder: Builder::default(),
            scope: ROOT,
            goal: c.target.clone(),
            pending: vec![],
        }
    }
    pub fn goal(&self) -> &Term {
        &self.goal
    }

    /// Enter a universal binder. Existing free variables move out one slot.
    pub fn intro(&mut self) -> Result<Term> {
        let (ty, p) = self.goal.bind("Forall")?;
        self.pending.push(Pending::Intro(self.scope));
        self.scope = self.builder.variable(self.scope, ty.clone());
        self.goal = p.clone();
        Ok(Term::Var(0))
    }
    pub fn assume(&mut self) -> Result<usize> {
        let (_, h, p) = self.goal.binary_args("Imp")?;
        self.pending.push(Pending::Intro(self.scope));
        self.scope = self.builder.assume(self.scope, h.clone());
        self.goal = p.clone();
        Ok(0)
    }
    pub fn exists(&mut self, x: Term) -> Result<()> {
        let new = self.goal.bind("Exists")?.1.open(&x)?;
        self.pending
            .push(Pending::Witness(std::mem::replace(&mut self.goal, new), x));
        Ok(())
    }
    pub fn unfold(&mut self, f: &Definition) -> Result<()> {
        let new = f.unfold(&self.goal)?;
        self.pending.push(Pending::Unfold(
            f.id.clone(),
            std::mem::replace(&mut self.goal, new),
        ));
        Ok(())
    }
    pub fn refl(self) -> Result<Certificate> {
        let (_, l, r) = self.goal.equation()?;
        if l != r {
            return Err("reflexivity: sides differ".into());
        }
        let x = l.clone();
        self.by(|b, s, _| Ok(b.step(s, Inference::Refl(x))))
    }
    pub fn hypothesis(self, index: usize) -> Result<Certificate> {
        self.by(|b, s, _| Ok(b.step(s, Inference::Hyp(index))))
    }

    /// Any function that constructs a proof of the current goal can close it.
    pub fn by(
        mut self,
        f: impl FnOnce(&mut Builder, ScopeId, &Term) -> Result<StepId>,
    ) -> Result<Certificate> {
        let mut proof = f(&mut self.builder, self.scope, &self.goal)?;
        for pending in self.pending.into_iter().rev() {
            let rule = match pending {
                Pending::Intro(parent) => {
                    self.scope = parent;
                    Inference::Intro(proof)
                }
                Pending::Witness(p, x) => Inference::Witness(p, x, proof),
                Pending::Unfold(id, p) => Inference::Unfold(id, p, proof),
            };
            proof = self.builder.step(self.scope, rule);
        }
        Ok(self.builder.finish(proof))
    }
}

/// Compose equality proofs in order. The checker verifies every intermediate endpoint.
pub fn chain(
    builder: &mut Builder,
    scope: ScopeId,
    first: StepId,
    rest: impl IntoIterator<Item = StepId>,
) -> StepId {
    rest.into_iter().fold(first, |left, right| {
        builder.step(scope, Inference::Trans(left, right))
    })
}
