//! Evidence producers for the separate-compilation experiment.
use alaya::language::{DefaultSolver, Obligation, Solver};
use alaya::{Catalog, Certificate, Result, prove};

pub struct Bounds;
impl Solver for Bounds {
    fn propose(&self, db: &Catalog, o: &Obligation) -> Result<Certificate> {
        if o.solver != "enclose" {
            return DefaultSolver.propose(db, o);
        }
        prove(db, &o.claim, |proof| {
            proof.unfold("limits.cap")?;
            proof.both(|p| p.auto(), |p| p.auto())
        })
        .map_err(|e| e.to_string())
    }
}
