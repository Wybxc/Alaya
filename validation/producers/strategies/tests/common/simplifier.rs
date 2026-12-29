use alaya::{Catalog, Claim, Term, Ty};
use expression_search::{certify, eval};
use expressions::simplifier::{Expr, simplify};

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

/// Try two shapes, including zeros exposed by earlier simplifications.
pub fn cases() -> [(&'static str, Expr, Expr); 2] {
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
