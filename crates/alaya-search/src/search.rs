//! Strategies can propose evidence for a leaf. They have no method for
//! changing the plan that the independent verifier will reconstruct.
use crate::{Catalog, Certificate, Claim, ProofResult, Result, Rule, Tactic, Term, prove};
use alaya_ir::requests::{Obligation, Solver};

pub struct DefaultSolver;

fn is_equation(mut t: &Term) -> bool {
    while let Ok((_, body)) = t.bind("Forall") {
        t = body;
    }
    t.equation().is_ok()
}

fn normalize(p: &mut Tactic, db: &Catalog, c: &Claim) -> ProofResult<()> {
    let mut equations = Vec::new();
    for ((h, _, _), t) in p.facts().zip(c.hypotheses.iter().rev()) {
        if is_equation(t) {
            equations.push(Rule::from(h))
        }
    }
    for id in &c.allowed {
        if db.theorem(id).is_ok_and(|r| is_equation(&r.statement)) {
            equations.push(Rule::named(id));
        }
    }
    p.simplify(equations)?;
    p.auto()
}

impl Solver for DefaultSolver {
    fn propose(&self, catalog: &Catalog, job: &Obligation) -> Result<Certificate> {
        let c = &job.claim;
        match job.solver.as_str() {
            "auto" => prove(catalog, c, |p| {
                if p.attempt(|p| p.assumption()).is_ok()
                    || p.attempt(|p| normalize(p, catalog, c)).is_ok()
                {
                    Ok(())
                } else {
                    p.auto()
                }
            }),
            "simp" => prove(catalog, c, |p| normalize(p, catalog, c)),
            "assumption" => prove(catalog, c, |p| p.assumption()),
            "refl" => prove(catalog, c, |p| p.refl()),
            other => return Err(format!("unregistered solver {other}")),
        }
        .map_err(|e| e.to_string())
    }
}
