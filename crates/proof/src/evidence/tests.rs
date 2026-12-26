use super::*;
use alaya::{Catalog, Claim, Constant, Constructor};

fn profile() -> Profile {
    Profile {
        catalog: Catalog::standard(),
        families: vec![],
        covers: vec![],
        composition: vec![],
    }
}

fn parse(profile: &Profile, source: &str) -> Result<ProofExpr> {
    let ctx = Context {
        scope: Scope {
            profile,
            params: vec![],
            vars: vec![],
        },
        imports: &[],
        laws: vec![],
        facts: Default::default(),
        result: None,
        current: "test".into(),
        explicit: false,
    };
    ctx.proof_expression(&syn::parse_str(source).map_err(message)?, vec![])
}

fn job() -> Obligation {
    Obligation {
        claim: Claim::new("sample/step", Term::Const("True".into(), vec![])),
        role: "post".into(),
        site: (1, 1),
        solver: "none".into(),
        facts: vec![],
        assigned: None,
    }
}

#[test]
fn sibling_scopes_are_hygienic() {
    let p = profile();
    let proof = parse(
        &p,
        "And::intro(forall(|n: Nat| { let h = Eq::refl(n); h }),
        forall(|n: Nat| { let h = Eq::refl(n); h }))",
    )
    .unwrap();
    assert_eq!(proof.binders.len(), 2);
    assert_ne!(proof.binders[0].0, proof.binders[1].0);
    assert_eq!(proof.lets.len(), 5);
    assert_ne!(proof.lets[0].0, proof.lets[2].0);
    for i in [0, 1] {
        let Binding(local, ctx, op, _) = &proof.lets[2 * i];
        assert_eq!(ctx.as_ref(), Some(&proof.binders[i].0));
        assert_eq!(op, &Head::Refl(Term::Var(0)));
        assert_eq!(
            proof.lets[2 * i + 1].3.as_slice(),
            std::slice::from_ref(local)
        );
    }
    assert!(parse(&p, "And::intro(imply(True, |h| h), h)").is_err());
}

#[test]
fn cannot_hide_policies_inside_terms() {
    let p = profile();
    for src in [
        "Eq::refl(#[proof(_)] True)",
        "imply(True, |h| #[by(auto)] h)",
        "{ #[proof(_)] let h = Eq::refl(True); h }",
    ] {
        let err = parse(&p, src).unwrap_err();
        assert!(err.contains("misplaced attribute"), "{err}");
    }
}

#[test]
fn open_signature_symbols_escape_individually() {
    let mut p = profile();
    let id = "odd type 🦀";
    let ty = Ty::Con(id.into(), vec![]);
    p.catalog.types.push(Constructor {
        id: id.into(),
        arity: 0,
    });
    let c = "λ::\"雪\"\n";
    p.catalog.constants.push(Constant {
        id: c.into(),
        params: 0,
        ty: ty.clone(),
    });
    let e = ProofExpr {
        binders: vec![Binder("context".into(), None, Parameter::Arbitrary(ty))],
        lets: vec![Binding(
            "eq".into(),
            None,
            Head::Refl(Term::Const(c.into(), vec![])),
            vec![],
        )],
        result: "eq".into(),
    };
    let source = print::proof(&job(), &e).unwrap();
    assert!(source.contains("type_symbol!(") && source.contains("symbol!("));
    let m = syn::parse_str::<syn::ItemMacro>(&source).unwrap();
    let entry: Entry = m.mac.parse_body().unwrap();
    let recovered = Context {
        scope: Scope {
            profile: &p,
            params: vec![],
            vars: vec![],
        },
        imports: &[],
        laws: vec![],
        facts: Default::default(),
        result: None,
        current: "test".into(),
        explicit: false,
    }
    .proof_expression(&entry.expr, vec![])
    .unwrap();
    assert_eq!(recovered, e);
}

#[test]
fn source_names_are_single_tokens() {
    let p = profile();
    let valid = parse(&p, "Eq::refl(True)").unwrap();
    for bad in ["x = 5; let y", "eq //", "two words", "struct", "", "/"] {
        let mut e = valid.clone();
        e.lets[0].0 = bad.into();
        e.result = bad.into();
        assert!(print::proof(&job(), &e).is_err(), "{bad}");
        let mut e = valid.clone();
        e.result = bad.into();
        assert!(print::proof(&job(), &e).is_err(), "{bad}");
    }
}

#[test]
fn pure_weakening_crosses_each_ancestor_once() {
    let p = profile();
    let hidden = parse(
        &p,
        "{ let a = Eq::refl(True); forall(|x: Prop| imply(x, |h| a)) }",
    )
    .unwrap();
    let explicit = parse(
        &p,
        "{ let a = Eq::refl(True); forall(|x: Prop| {
        let b = weaken(a); imply(x, |h| weaken(b))
    }) }",
    )
    .unwrap();
    assert_eq!(
        hidden.lets.iter().map(|b| (&b.1, &b.2)).collect::<Vec<_>>(),
        explicit
            .lets
            .iter()
            .map(|b| (&b.1, &b.2))
            .collect::<Vec<_>>()
    );
    assert_eq!(hidden.lets[1].3, [hidden.lets[0].0.clone()]);
    assert_eq!(hidden.lets[2].3, [hidden.lets[1].0.clone()]);
    assert!(
        parse(
            &p,
            "{ let x = arbitrary::<Prop>(); let y = arbitrary::<Prop>();
        let a = within(x, Eq::refl(x)); within(y, a) }"
        )
        .is_err()
    );
}

#[test]
fn alternating_application_eliminates_exactly_the_given_binders() {
    let p = profile();
    let expression = parse(
        &p,
        "imply(Imp(True, Forall(|q: Prop| Imp(q, q))), |step|
        imply(True, |h| step(h, True, h)))",
    )
    .unwrap();
    let ops: Vec<_> = expression.lets.into_iter().map(|b| b.2).collect();
    assert_eq!(
        ops,
        vec![
            Head::Premise(1),
            Head::Premise(0),
            Head::ModusPonens,
            Head::Specialize(vec![Term::Const("True".into(), vec![])]),
            Head::Premise(0),
            Head::ModusPonens,
            Head::Introduce,
            Head::Introduce
        ]
    );
}
