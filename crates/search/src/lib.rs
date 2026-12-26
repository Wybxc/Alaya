// Certifying baseline adapted from Alaya rust/client/src/simplifier.rs (Apache-2.0).
use alaya::{Catalog, Certificate, Claim, Result, Term, Ty, prove};
use svr_runtime::simplifier::Expr;

/// Symbolic evaluation in an arbitrary total environment Nat → Int.
pub fn eval(e: &Expr, env: &Term) -> Term {
    match e {
        Expr::Const(n) => Term::int(*n),
        Expr::Var(x) => env.clone().app(Term::nat(*x as u64)),
        Expr::Add(x, y) => Term::binary("Int.add", eval(x, env), eval(y, env)),
        Expr::Mul(x, y) => Term::binary("Int.mul", eval(x, env), eval(y, env)),
    }
}

pub fn equivalent(e: &Expr, output: &Expr) -> Claim {
    let env = Term::Var(0);
    Claim::new(
        "equivalent",
        Term::all(
            Ty::nat().arrow(Ty::int()),
            Term::eq(Ty::int(), eval(e, &env), eval(output, &env)),
        ),
    )
    .using(&["Int.add_zero"])
}

pub fn certify(db: &Catalog, claim: &Claim) -> Result<Certificate> {
    Ok(prove(db, claim, |ctx| {
        ctx.intro_named("env")?;
        ctx.simp(["Int.add_zero"])
    })?)
}

/// Try two shapes, including zeros exposed by earlier simplifications.
pub fn examples() -> [(&'static str, Expr, Expr); 2] {
    use Expr::*;
    let add = |x, y| Add(Box::new(x), Box::new(y));
    let mul = |x, y| Mul(Box::new(x), Box::new(y));
    let zero = |e| add(e, Const(0));
    [
        (
            "addition",
            zero(add(zero(Var(0)), zero(Var(1)))),
            add(Var(0), Var(1)),
        ),
        (
            "product",
            mul(add(Var(2), zero(Const(0))), zero(Const(-3))),
            mul(Var(2), Const(-3)),
        ),
    ]
}

#[test]
fn baseline() {
    for (_, input, expected) in examples() {
        let output = svr_runtime::simplifier::simplify(input.clone());
        assert_eq!(output, expected);
        certify(&Catalog::standard(), &equivalent(&input, &output)).unwrap();
    }
}
