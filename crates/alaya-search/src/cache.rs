//! Incremental suggestions keyed by structural input. A hit avoids the
//! solver but still returns an ordinary, independently replayable certificate.
use crate::{Catalog, Certificate, Claim, Result, Theorem};
use alaya_ir::requests::{Evidence, Obligation, Requests, Solver};
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, fs, path::Path};

#[derive(Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct Key {
    goal: Claim,
    strategy: String,
    rules: Vec<Theorem>,
}

impl Key {
    fn new(db: &Catalog, job: &Obligation) -> Result<Self> {
        let mut rules = Vec::new();
        for id in &job.claim.allowed {
            rules.push(db.theorem(id)?.clone());
        }
        Ok(Self {
            goal: job.claim.clone(),
            strategy: job.solver.clone(),
            rules,
        })
    }
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Record {
    key: Key,
    suggestion: Certificate,
}

#[derive(Debug, Default, Serialize, Deserialize)]
#[serde(transparent)]
pub struct Cache(BTreeMap<String, Record>);

#[derive(Debug, Default, Serialize)]
pub struct Activity {
    pub searched: Vec<String>,
    pub reused: Vec<String>,
    pub solvers: BTreeMap<String, usize>,
}

impl Cache {
    pub fn fill(
        self,
        requests: &Requests,
        solver: &impl Solver,
    ) -> Result<(Self, Activity, Evidence)> {
        let mut next = Cache::default();
        let mut activity = Activity::default();
        let mut answers = Evidence::default();
        for job in requests.plans.iter().flat_map(|p| &p.jobs) {
            let id = &job.claim.name;
            if let Some(fixed) = &job.assigned {
                // A matching proposition can have multiple proofs. A cache
                // must never choose among them on behalf of the author.
                answers.answers.push((id.clone(), fixed.clone()));
                continue;
            }
            let key = Key::new(&requests.catalog, job)?;
            let suggestion = if let Some(r) = self.0.get(id).filter(|r| r.key == key) {
                activity.reused.push(id.clone());
                r.suggestion.clone()
            } else {
                activity.searched.push(id.clone());
                *activity.solvers.entry(job.solver.clone()).or_default() += 1;
                solver
                    .propose(&requests.catalog, job)
                    .map_err(|e| format!("{}:{}: {id}: {e}", job.site.0, job.site.1))?
            };
            answers.answers.push((id.clone(), suggestion.clone()));
            if next
                .0
                .insert(id.clone(), Record { key, suggestion })
                .is_some()
            {
                return Err(format!("duplicate obligation {id}"));
            }
        }
        Ok((next, activity, answers))
    }
}

pub fn cached_search(
    solver: &impl Solver,
    jobs: &str,
    store: &Path,
    report: &Path,
) -> Result<Evidence> {
    let cache: Cache = match fs::read(store) {
        Ok(data) => serde_json::from_slice(&data).unwrap_or_default(),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Cache::default(),
        Err(e) => return Err(e.to_string()),
    };
    let (cache, activity, evidence) = cache.fill(&Requests::decode(jobs)?, solver)?;
    fs::write(
        store,
        serde_json::to_vec(&cache).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())?;
    fs::write(
        report,
        serde_json::to_vec_pretty(&activity).map_err(|e| e.to_string())?,
    )
    .map_err(|e| e.to_string())?;
    Ok(evidence)
}
