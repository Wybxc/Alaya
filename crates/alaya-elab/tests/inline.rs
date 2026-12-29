#![cfg(feature = "language")]
use alaya_elab::language::inline::{Evidence, parse};

#[test]
fn rule_uses_prior_proof_and_local_terms() {
    let steps = parse(
        "let h: proof!(x < 10) = auto(); assert!(x+1 <= 10, Int::next_le_of_lt(x, 10, h)); auto()",
    )
    .unwrap();
    let Evidence::Rule {
        name,
        args,
        premises,
    } = &steps[1].evidence
    else {
        panic!("expected a rule")
    };
    assert_eq!(name, "Int.next_le_of_lt");
    assert_eq!(args.len(), 2);
    assert_eq!(premises, &[Some(0)]);
    assert!(steps[2].claim.is_none() && matches!(steps[2].evidence, Evidence::Auto));
}

#[test]
fn scope_is_local_and_ordered() {
    for script in [
        "",
        "let h: proof!(true) = h; h",
        "let x = 7; x",
        "let h: proof!(true) = auto(); let h: proof!(true) = auto(); h",
        "Int::le_trans(auto(), 1)",
        "unsafe { auto() }",
    ] {
        assert!(parse(script).is_err(), "{script}");
    }
    assert!(matches!(parse("_").unwrap()[0].evidence, Evidence::Hole));
    assert!(matches!(
        parse("true, {auto()}").unwrap()[0].evidence,
        Evidence::Auto
    ));
}
