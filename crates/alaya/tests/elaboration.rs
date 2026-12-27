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
        proof.steps.iter().find_map(|(_, step)| match step {
            Inference::Witness(_, witness, _) => Some(witness),
            _ => None,
        }),
        Some(Term::Var(1))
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
    let mut direct = Tactic::new(&witness_goal()).unwrap();
    let x = direct.intro_named("x").unwrap();
    direct.intro().unwrap();
    direct.exists(x).unwrap();
    direct.refl().unwrap();
    assert_eq!(proof, direct.finish().unwrap());
}

#[test]
fn using_does_not_silently_search_all_known_facts() {
    let mut goal = Claim::new("chain", Term::eq(Ty::nat(), Term::Var(2), Term::Var(0)));
    goal.vars = vec![Ty::nat(); 3];
    goal.hypotheses = vec![
        Term::eq(Ty::nat(), Term::Var(1), Term::Var(0)),
        Term::eq(Ty::nat(), Term::Var(2), Term::Var(1)),
    ];
    let mut ctx = Tactic::new(&goal).unwrap();
    let ids: Vec<_> = ctx.facts().map(|(h, _, _)| h).collect();
    assert!(ctx.using([ids[0]]).is_err());
    assert!(ctx.using([ids[1]]).is_err());
    ctx.using(ids).unwrap();
    ctx.finish().unwrap();
}

#[test]
fn a_local_lemma_cannot_escape_into_a_sibling_block() {
    let t = Term::symbol("True");
    let claim = Claim::new("two", Term::and(t.clone(), t)).using(&["True.intro"]);
    let mut ctx = Tactic::new(&claim).unwrap();
    let slot = std::cell::Cell::new(None);
    let err = ctx
        .both(
            |p| {
                let h = p.have("only_here", constant("True"), |q| q.exact("True.intro"))?;
                slot.set(Some(h));
                p.exact(h)
            },
            |p| p.exact(slot.get().unwrap()),
        )
        .unwrap_err();
    assert!(err.reason.contains("not in scope"));
    assert_eq!(err.branches.last().unwrap(), "right");
    assert!(ctx.finish().is_err());
}

#[test]
fn a_true_conclusion_does_not_discharge_an_incorrect_assertion() {
    let claim = Claim::new("demo", Term::symbol("True")).using(&["True.intro"]);
    let err = prove(&Catalog::standard(), &claim, |ctx| {
        ctx.have("incorrect", eq(nat(1), nat(0)), |p| p.auto())?;
        ctx.auto()
    })
    .unwrap_err();
    assert_eq!(err.goal, "1 = 0");
    assert_eq!(err.branches.last().unwrap(), "incorrect");
}

#[test]
fn unused_subproofs_are_distinct_from_reachable_dependencies() {
    let mut b = Builder::default();
    b.step(ROOT, Inference::Fact("Nat.add_zero".into(), vec![]));
    let end = b.step(ROOT, Inference::Fact("True.intro".into(), vec![]));
    let c = b.finish(end);
    assert_eq!(c.references().len(), 2);
    assert_eq!(c.dependencies().unwrap(), ["True.intro"].into());
}
