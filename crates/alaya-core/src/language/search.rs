//! Strategies can propose evidence for a leaf. They have no method for
//! changing the plan that the independent verifier will reconstruct.
use crate::{Catalog, Certificate, Claim, ProofResult, Result, Rule, Tactic, Term, prove};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Obligation {
    pub claim: Claim,
    pub role: String,
    pub site: (usize, usize),
    pub solver: String,
    pub facts: Vec<String>,
    /// Deterministic elaboration of a complete author expression. The
    /// verifier independently recomputes this exact proposal at replay.
    #[serde(default)]
    pub assigned: Option<Certificate>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Plan {
    pub claim: Claim,
    pub jobs: Vec<Obligation>,
    pub assembly: Option<Certificate>,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Requests {
    format: String,
    pub catalog: Catalog,
    pub plans: Vec<Plan>,
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Evidence {
    format: String,
    pub answers: Vec<(String, Certificate)>,
}

impl Default for Evidence {
    fn default() -> Self {
        Self {
            format: "alaya/evidence/1".into(),
            answers: vec![],
        }
    }
}

pub trait Solver {
    fn propose(&self, catalog: &Catalog, job: &Obligation) -> Result<Certificate>;
}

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

impl Requests {
    pub fn decode(text: &str) -> Result<Self> {
        let requests: Self = serde_json::from_str(text).map_err(|e| e.to_string())?;
        if requests.format != "alaya/obligations/1" {
            return Err("wrong obligation version".into());
        }
        Ok(requests)
    }

    /// Collect only evidence already assigned by elaboration. This is the
    /// `--no-search` boundary. Even a cached answer cannot fill a hole.
    pub fn close(&self) -> Result<Evidence> {
        let mut out = Evidence::default();
        for job in self.plans.iter().flat_map(|p| &p.jobs) {
            let cert = job.assigned.clone().ok_or_else(|| {
                format!(
                    "{}:{}: {}: unfilled hole (search disabled). Supply explicit evidence or allow solver '{}'.",
                    job.site.0, job.site.1, job.claim.name, job.solver
                )
            })?;
            out.answers.push((job.claim.name.clone(), cert));
        }
        Ok(out)
    }

    pub fn solve(&self, solver: &impl Solver) -> Result<Evidence> {
        let mut out = Evidence::default();
        for job in self.plans.iter().flat_map(|p| &p.jobs) {
            let cert = if let Some(proof) = &job.assigned {
                proof.clone()
            } else {
                solver.propose(&self.catalog, job).map_err(|e| {
                    format!("{}:{}: {}: {e}", job.site.0, job.site.1, job.claim.name)
                })?
            };
            out.answers.push((job.claim.name.clone(), cert));
        }
        Ok(out)
    }
}
