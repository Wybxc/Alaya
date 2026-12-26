use alaya::*;

fn add(x: Term, y: Term) -> Term {
    Term::binary("Nat.add", x, y)
}

#[test]
fn two_occurrences_and_explicit_selection() {
    let x = Term::Var(0);
    let sum = add(x, Term::nat(0));
    let p = Term::eq(Ty::nat(), sum.clone(), sum);
    let c = Claim::new("twice", Term::all(Ty::nat(), p)).using(&["Nat.add_zero"]);
    let mut ctx = Tactic::new(&c).unwrap();
    ctx.intro().unwrap();
    assert_eq!(
        ctx.candidates("Nat.add_zero").unwrap(),
        ["x = x + 0", "x + 0 = x"]
    );
    let err = ctx.rewrite_nth("Nat.add_zero", 3).unwrap_err();
    assert!(err.reason.contains("2 candidate"));
    ctx.rewrite_nth("Nat.add_zero", 2).unwrap();
    ctx.rewrite("Nat.add_zero").unwrap();
    ctx.refl().unwrap();
    ctx.finish().unwrap();
}

#[test]
fn polymorphism_and_argument_order_are_inferred() {
    let a = Ty::Param(0);
    let list = Ty::list(a.clone());
    let x = Term::Var(0);
    let p = Term::eq(
        list.clone(),
        Term::append(a.clone(), Term::nil(a.clone()), x.clone()),
        x,
    );
    let mut goal = Claim::new("polymorphic", Term::all(list, p)).using(&["List.nil_append"]);
    goal.params = 1;
    let c = prove(&Catalog::standard(), &goal, |ctx| {
        let xs = ctx.intro_named("xs")?;
        ctx.show(eq(append(nil(), xs), xs), |t| t.exact("List.nil_append"))
    })
    .unwrap();
    assert!(matches!(&c.steps[0].1,Inference::Fact(_,ts) if ts == &[a]));
    assert!(matches!(&c.steps[1].1,Inference::Specialize(_,xs) if xs == &[Term::Var(0)]));
}

#[test]
fn an_undetermined_argument_is_reported() {
    let mut db = Catalog::standard();
    db.rules.push(Theorem {
        id: "unused".into(),
        params: 0,
        statement: Term::all(Ty::nat(), Term::symbol("True")),
    });
    let goal = Claim::new("missing", Term::symbol("True")).using(&["unused"]);
    let mut ctx = Tactic::with_catalog(&db, &goal).unwrap();
    assert!(
        ctx.apply("unused")
            .unwrap_err()
            .reason
            .contains("argument 1 (Nat)")
    );
    let known = ctx.invoke("instantiated", "unused", [nat(0)]).unwrap();
    ctx.exact(known).unwrap();
}

#[test]
fn nondecreasing_rules_are_bounded_and_transactional() {
    let db = Catalog::standard();
    let mut b = Builder::default();
    let mut simp = Simplifier::new(&db);
    simp.add("Nat.add_zero", Direction::Backward).unwrap();
    simp.fuel = 3;
    let zero = Term::nat(0);
    let err = simp.simplify(&mut b, ROOT, 0, &[], &zero).unwrap_err();
    assert!(err.contains("exhausted 3"));
    assert_eq!(b.step(ROOT, Inference::Refl(zero)), 0);
}

#[test]
fn matching_checks_repeated_holes_and_prevents_capture() {
    let n = Ty::nat();
    let x = Term::Var(0);
    let mut db = Catalog::standard();
    // Synthetic schemas only exercise matching, never the verifier's catalog.
    db.rules.push(Theorem {
        id: "repeat".into(),
        params: 0,
        statement: Term::all(
            n.clone(),
            Term::eq(n.clone(), add(x.clone(), x.clone()), x.clone()),
        ),
    });
    let wrap = |x| Term::lam(n.clone(), x);
    db.rules.push(Theorem {
        id: "closed".into(),
        params: 0,
        statement: Term::all(
            n.clone(),
            Term::eq(
                n.clone().arrow(n.clone()),
                wrap(Term::Var(1)),
                wrap(Term::nat(1)),
            ),
        ),
    });
    let mut simp = Simplifier::new(&db);
    simp.add("repeat", Direction::Forward)
        .unwrap()
        .add("closed", Direction::Forward)
        .unwrap();
    let mut b = Builder::default();
    assert!(
        simp.once(&mut b, ROOT, 0, &[], &add(Term::nat(0), Term::nat(1)))
            .unwrap()
            .is_none()
    );
    assert!(simp.once(&mut b, ROOT, 0, &[], &wrap(x)).unwrap().is_none());
    assert!(
        simp.once(&mut b, ROOT, 0, &[], &wrap(Term::nat(0)))
            .unwrap()
            .is_some()
    );
}
