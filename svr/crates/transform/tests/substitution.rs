use svr_runtime::simplifier::Expr::*;
use svr_transform::substitute;

#[test]
fn duplicate_without_recursing_into_the_replacement() {
    let x = Var(0);
    let val = Add(x.clone().into(), Const(i64::MIN).into());
    let template = Mul(x.clone().into(), Add(x.into(), Var(1).into()).into());
    let out = substitute(template, 0, &val);
    assert_eq!(
        out,
        Mul(
            val.clone().into(),
            Add(val.clone().into(), Var(1).into()).into()
        )
    );
    let Mul(left, right) = out else {
        unreachable!()
    };
    let Add(second, _) = *right else {
        unreachable!()
    };
    assert!(!std::ptr::eq(&*left, &*second));
}

#[test]
fn machine_boundaries_and_no_occurrence() {
    let x = Var(usize::MAX);
    let val = Const(i64::MAX);
    assert_eq!(substitute(x.clone(), usize::MAX, &val), val);
    assert_eq!(substitute(x.clone(), 0, &val), x);
    assert_eq!(substitute(Const(0), 0, &x), Const(0));
}
