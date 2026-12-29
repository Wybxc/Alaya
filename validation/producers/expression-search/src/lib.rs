// Certifying baseline adapted from Alaya validation/producers/strategies/src/simplifier.rs (Apache-2.0).
use alaya::{Catalog, Certificate, Claim, Result, Term, prove};
use expressions::simplifier::Expr;

/// Symbolic evaluation in an arbitrary total environment Nat → Int.
pub fn eval(e: &Expr, env: &Term) -> Term {
    match e {
        Expr::Const(n) => Term::int(*n),
        Expr::Var(x) => env.clone().app(Term::nat(*x as u64)),
        Expr::Add(x, y) => Term::binary("Int.add", eval(x, env), eval(y, env)),
        Expr::Mul(x, y) => Term::binary("Int.mul", eval(x, env), eval(y, env)),
    }
}

pub fn certify(db: &Catalog, claim: &Claim) -> Result<Certificate> {
    Ok(prove(db, claim, |ctx| {
        ctx.intro_named("env")?;
        ctx.simp(["Int.add_zero"])
    })?)
}
