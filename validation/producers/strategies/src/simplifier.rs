//! A small, ordinary Rust program followed by a separate certifying search.
//! Only the latter depends on Alaya.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Const(i64),
    Var(usize),
    Add(Box<Expr>, Box<Expr>),
    Mul(Box<Expr>, Box<Expr>),
}

/// The program we want to verify in the future. No machine arithmetic,
/// mutable references or calls into a proof builder.
pub fn simplify(e: Expr) -> Expr {
    use Expr::*;
    match e {
        Const(_) | Var(_) => e,
        Add(x, y) => {
            let x = simplify(*x);
            match simplify(*y) {
                Const(0) => x,
                y => Add(Box::new(x), Box::new(y)),
            }
        }
        Mul(x, y) => Mul(Box::new(simplify(*x)), Box::new(simplify(*y))),
    }
}

use alaya::{Catalog, Certificate, Claim, Result, Term, Ty, prove};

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

pub fn under_lambda(db: &Catalog) -> Result<(Claim, Certificate)> {
    let n = Ty::nat();
    let f = Term::lam(
        n.clone(),
        Term::binary("Nat.add", Term::Var(0), Term::nat(0)),
    );
    let g = Term::lam(n.clone(), Term::Var(0));
    let list = Ty::list(n.clone());
    let map = |fn_| {
        Term::poly("List.map", [n.clone(), n.clone()])
            .app(fn_)
            .app(Term::Var(0))
    };
    let claim = Claim::new(
        "map_identity",
        Term::all(list.clone(), Term::eq(list, map(f), map(g))),
    )
    .using(&["Nat.add_zero"]);
    let proof = prove(db, &claim, |ctx| {
        ctx.intro_named("xs")?;
        ctx.simp(["Nat.add_zero"])
    })?;
    Ok((claim, proof))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wrong_output_cannot_be_certified() {
        let e = Expr::Add(Box::new(Expr::Var(0)), Box::new(Expr::Const(0)));
        let wrong = Expr::Const(0);
        // At env(0) = 1, the proposed equation would say 1 = 0.
        assert!(certify(&Catalog::standard(), &equivalent(&e, &wrong)).is_err());
    }

    #[test]
    fn preserves_machine_literal_boundaries() {
        for c in [i64::MIN, 0, i64::MAX] {
            let input = Expr::Add(Box::new(Expr::Const(c)), Box::new(Expr::Const(0)));
            let output = simplify(input.clone());
            assert_eq!(output, Expr::Const(c));
            certify(&Catalog::standard(), &equivalent(&input, &output)).unwrap();
        }
    }
}
