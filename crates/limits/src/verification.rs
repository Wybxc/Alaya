//! Public mathematical API and a domain strategy. Neither one imports
//! the implementation module.
use alaya::language::{Book, DefaultSolver, Interface, Obligation, Profile, Solver};
use alaya::{Catalog, Certificate, Result, logic, prove};

include!("laws.rs");

#[logic(id = "limits.cap")]
pub fn cap(a: Int, b: Int, top: Int) -> Prop {
    a <= top && b <= top
}

pub fn export(profile: Profile) -> Result<(Interface, Book)> {
    let d = cap()?;
    let mut local = profile.clone();
    local.catalog.declare(&d)?;
    let book = limits::BOOK.lower(&local, &[])?;
    let header = Interface::from_book(&profile, &book, vec![d], &["limits::enclose"])?;
    Ok((header, book))
}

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
