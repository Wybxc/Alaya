//! Public mathematical API and a domain strategy. Neither one imports
//! the implementation module.
use alaya::language::{Book, DefaultSolver, Interface, Obligation, Profile, Solver};
use alaya::{Catalog, Certificate, Definition, Result, logic, prove};

include!("laws.rs");

#[logic]
pub fn cap(a: Int, b: Int, top: Int) -> Prop {
    a <= top && b <= top
}

fn declaration() -> Result<Definition> {
    let mut d = cap()?;
    d.id = "limits.cap".into();
    Ok(d)
}

pub fn export(mut profile: Profile) -> Result<(Interface, Book)> {
    let d = declaration()?;
    profile.catalog.declare(&d)?;
    let book = limits::BOOK.lower(&profile, &[])?;
    let header = Interface::from_book(&book, vec![d], &["limits::maximum"], &["limits::enclose"]);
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
