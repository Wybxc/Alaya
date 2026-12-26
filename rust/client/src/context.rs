//! Changes to unrelated binders should not require editing a proof.
use alaya::{Catalog, Certificate, Claim, Result, Term, Ty, eq, prove, theorem};

#[theorem]
fn transfer(a: Nat) -> Prop {
    implies(exists(|b: Nat| b == a), exists(|c: Nat| a == c))
}

/// The caller only knows that some b exists. Inside the continuation it
/// can use b to construct a new witness for a different proposition.
pub fn obtain(db: &Catalog) -> Result<(Claim, Certificate)> {
    let goal = Claim::from(transfer()?);
    let proof = prove(db, &goal, |p| {
        p.intro_named("a")?;
        let some_b = p.assume_named("some_b")?;
        p.obtain(some_b, "b", |p, b, h| {
            p.exists(b)?;
            p.using([h])
        })
    })?;
    Ok((goal, proof))
}

pub fn witness(db: &Catalog) -> Result<(Claim, Certificate)> {
    let n = Ty::nat();
    let goal = Claim::new(
        "first_witness",
        Term::all(
            n.clone(),
            Term::all(
                n.clone(),
                Term::exists(n.clone(), Term::eq(n, Term::Var(0), Term::Var(2))),
            ),
        ),
    );
    let proof = prove(db, &goal, |ctx| {
        let x = ctx.intro_named("x")?;
        let _y = ctx.intro_named("y")?;
        ctx.exists(x)?;
        ctx.refl()
    })?;
    Ok((goal, proof))
}

pub fn nested(db: &Catalog) -> Result<(Claim, Certificate)> {
    let n = Ty::nat();
    let p = |i| Term::eq(n.clone(), Term::Var(i), Term::Var(i));
    let goal = Claim::new(
        "stable_fact",
        Term::all(
            n.clone(),
            Term::imp(
                p(0),
                Term::all(
                    Ty::bool(),
                    Term::imp(Term::symbol("True"), Term::and(p(1), p(1))),
                ),
            ),
        ),
    );
    let proof = prove(db, &goal, |ctx| {
        let x = ctx.intro_named("x")?;
        let hx = ctx.assume_named("hx")?;
        ctx.intro_named("flag")?;
        ctx.assume_named("unrelated")?;
        ctx.both(|p| p.show(eq(x, x), |p| p.exact(hx)), |p| p.assumption())
    })?;
    Ok((goal, proof))
}
