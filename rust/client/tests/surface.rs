use alaya::*;
use alaya_examples::{lists, surface};

// A statement can be true even though a particular proposed proof is broken.
#[theorem]
#[ensures(True)]
fn ignored_assertion() {
    assert!(0 == 1);
}

// A host-language test with a >= b might never execute the broken else path.
#[theorem]
#[ensures(result >= a)]
#[ensures(result >= b)]
fn wrong_else(a: Int, b: Int) -> Int {
    if a >= b { a } else { a }
}

#[test]
fn mandatory_local_obligations_cannot_be_skipped() {
    let db = Catalog::standard();
    let p = ignored_assertion().unwrap();
    let c = p.claim().using(&["True.intro"]);
    let err = p.prove(&db, &c).unwrap_err();
    assert_eq!(err.goal, "0 = 1");
    assert!(err.location.file().ends_with("surface.rs"), "{err}");
    assert!(err.branches.iter().any(|case| case == "assertion"));
    prove(&db, &c, |ctx| ctx.exact("True.intro")).unwrap();

    let p = wrong_else().unwrap();
    let c = p
        .claim()
        .using(&["Int.le_cases", "Int.le_refl", "Int.le_of_lt"]);
    let err = p.prove(&db, &c).unwrap_err();
    assert!(err.branches.iter().any(|s| s == "else"), "{err}");
    assert!(err.to_string().contains("condition"));
}

#[test]
fn neither_proof_body_nor_theorem_header_can_change_the_claim() {
    let db = Catalog::standard();
    let mut c = lists::induction_claim();
    let program = surface::append_assoc().unwrap();
    c.allowed.retain(|id| id != "List.induction");
    assert!(
        program
            .prove(&db, &c)
            .unwrap_err()
            .reason
            .contains("not allowed")
    );
    c.target = Term::symbol("True");
    assert!(
        program
            .prove(&db, &c)
            .unwrap_err()
            .reason
            .contains("differs")
    );
}

#[test]
fn witness_search_respects_opacity() {
    let mut claim = alaya_examples::arithmetic::double_even(Ty::int());
    claim.definitions[0].transparency = Transparency::Opaque;
    let mut ctx = Tactic::new(&claim).unwrap();
    let n = ctx.intro().unwrap();
    let err = ctx.witness(n).unwrap_err();
    assert!(err.reason.contains("opaque"), "{err}");
    ctx.unfold("even").unwrap();
    ctx.exists(n).unwrap();
    ctx.refl().unwrap();
    ctx.finish().unwrap();
}
