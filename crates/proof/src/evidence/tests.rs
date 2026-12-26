use super::*;
use alaya::{Catalog, Claim, Constant, Constructor};

fn profile() -> Profile {
    Profile {
        catalog: Catalog::standard(),
        families: vec![],
        covers: vec![],
    }
}

fn parse(profile: &Profile, source: &str) -> Result<ProofExpr> {
    let ctx = Context {
        scope: Scope {
            profile,
            params: vec![],
            vars: vec![],
        },
        laws: vec![],
        facts: vec![],
        result: None,
        current: "test".into(),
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
        laws: vec![],
        facts: vec![],
        result: None,
        current: "test".into(),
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
