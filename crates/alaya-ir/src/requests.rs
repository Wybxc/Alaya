//! Typed solver requests and replies. The solver can supply only a
//! certificate for a leaf, never a different obligation or assembly.
use crate::{Catalog, Certificate, Claim, Result};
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
