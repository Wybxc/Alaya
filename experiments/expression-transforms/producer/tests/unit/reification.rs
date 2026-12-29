use super::*;

#[test]
fn reification_respects_machine_boundaries() {
    let roundtrip = |e: Expr| assert_eq!(reify(&eval(&e, &Term::Var(0))), Some(e));
    for c in [i64::MIN, -1, 0, 7, i64::MAX] {
        roundtrip(Expr::Const(c));
    }
    roundtrip(Expr::Var(usize::MAX));
    assert!(reify(&Term::symbol("Int.ofNat").app(Term::nat(u64::MAX))).is_none());
}

#[test]
fn slot_must_not_capture_a_free_index() {
    let free = Term::Var(1).app(Term::nat(0));
    let body = Term::binary("Int.add", Term::Var(0), free);
    assert!(arithmetic(&body, Some(0)).is_none());
    let rhs = Term::binary("Int.add", Term::int(7), Term::Var(0).app(Term::nat(0)));
    let r = compose::produce(&body, &Term::int(7), &rhs).unwrap();
    assert_eq!(r[3], 1);
}
