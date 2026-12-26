use alaya::*;

fn witness_goal() -> Claim {
    let n = Ty::nat();
    Claim::new(
        "first_witness",
        Term::all(
            n.clone(),
            Term::all(
                n.clone(),
                Term::exists(n.clone(), Term::eq(n, Term::Var(0), Term::Var(2))),
            ),
        ),
    )
}

#[test]
fn an_old_variable_keeps_its_identity() {
    let mut ctx = Tactic::new(&witness_goal()).unwrap();
    let x = ctx.intro().unwrap();
    let y = ctx.intro().unwrap();
    assert_ne!(x, y);
    ctx.exists(x).unwrap();
    ctx.refl().unwrap();
    let proof = ctx.finish().unwrap();
    assert!(matches!(
        proof.steps[1].1,
        Inference::Witness(_, Term::Var(1), _)
    ));
}

#[test]
fn a_wrong_witness_explains_the_remaining_goal() {
    let err = prove(&Catalog::standard(), &witness_goal(), |ctx| {
        ctx.intro_named("x")?;
        let y = ctx.intro_named("y")?;
        ctx.exists(y)?;
        ctx.refl()
    })
    .unwrap_err();
    assert_eq!(err.goal, "y = x");
    assert!(err.to_string().contains("x : Nat"));
    assert!(err.to_string().contains("witness y"));
    assert!(err.location.file().ends_with("elaboration.rs"));
}

#[test]
fn a_handle_from_another_proof_is_never_resolved_by_position() {
    let mut foreign = Tactic::new(&witness_goal()).unwrap();
    let x = foreign.intro().unwrap();
    let mut ctx = Tactic::new(&witness_goal()).unwrap();
    ctx.intro().unwrap();
    ctx.intro().unwrap();
    assert!(
        ctx.exists(x)
            .unwrap_err()
            .to_string()
            .contains("not in scope")
    );
}

#[test]
fn variables_survive_arbitrary_intervening_binders() {
    for depth in [0, 1, 2, 10, 96] {
        let mut goal = Term::exists(
            Ty::nat(),
            Term::eq(Ty::nat(), Term::Var(0), Term::Var(depth + 1)),
        );
        for _ in 0..depth {
            goal = Term::all(Ty::bool(), goal);
        }
        let claim = Claim::new("more_binders", Term::all(Ty::nat(), goal));
        let mut ctx = Tactic::new(&claim).unwrap();
        let x = ctx.intro().unwrap();
        for _ in 0..depth {
            ctx.intro().unwrap();
        }
        ctx.exists(x).unwrap();
        ctx.refl().unwrap();
        assert!(ctx.finish().is_ok());
    }
}

#[test]
fn failed_blocks_restore_the_parent_and_erase_partial_steps() {
    let mut ctx = Tactic::new(&witness_goal()).unwrap();
    let x = ctx.intro_named("x").unwrap();
    let goal = ctx.goal();
    let err = ctx
        .attempt(|p| {
            let y = p.intro_named("y")?;
            p.have("unrelated", eq(x, x), |b| b.refl())?;
            p.exists(y)?;
            p.refl()
        })
        .unwrap_err();
    assert!(err.to_string().contains("unrelated"));
    assert_eq!(ctx.goal(), goal);
    assert_eq!(ctx.facts().count(), 0);
    ctx.intro().unwrap();
    ctx.exists(x).unwrap();
    ctx.refl().unwrap();
    let proof = ctx.finish().unwrap();
    assert_eq!(proof.scopes.len(), 2);
    assert_eq!(proof.steps.len(), 4);
}
