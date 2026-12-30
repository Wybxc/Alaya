#![cfg(feature = "language")]
use alaya_elab::language::inline::{Evidence, parse};

#[test]
fn rule_uses_prior_proof_and_local_terms() {
    let steps = parse(
        "let h: proof!(x < 10) = auto(); assert!(x+1 <= 10, Int::next_le_of_lt(x, 10, h)); auto()",
    )
    .unwrap();
    let Evidence::Local(t) = &steps[1].evidence else {
        panic!("expected a local theorem")
    };
    assert!(!t.spatial);
    assert_eq!(t.arguments.len(), 1);
    assert_eq!(t.premises, [0]);
    let declaration = t.declaration("bound");
    assert!(declaration.contains("Int :: next_le_of_lt"));
    assert!(declaration.contains("h : proof !"));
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

#[test]
fn calls_consume_occurrences_and_bind_fresh_results() {
    let steps = parse(
        "let pre: proof!(x < 255) = auto();
         let (left, middle, right) = resources(x, y, z);
         let (first, last) = apply_spec(crate::exchange, right, left);
         frame()",
    )
    .unwrap();
    let Evidence::ApplySpec(plan) = &steps[1].evidence else {
        panic!("expected a call")
    };
    assert_eq!(plan.places.len(), 3);
    assert_eq!(plan.inputs, [2, 0]);
    assert_eq!(plan.returned, [1, 3, 4]);
    let steps =
        parse("let cell = resources(*p); let new = apply_spec(inc, cell); frame(new)").unwrap();
    let Evidence::ApplySpec(plan) = &steps[0].evidence else {
        panic!("expected a call")
    };
    assert_eq!(plan.returned, [1]);
}

#[test]
fn calls_reject_ambiguous_or_stale_handles() {
    for (script, diagnostic) in [
        (
            "let (a, b) = resources(x); _",
            "one spatial hypothesis per field",
        ),
        (
            "let (a, a) = resources(x, y); _",
            "duplicate spatial binding",
        ),
        (
            "let a: proof!(true) = auto(); let a = resources(x); _",
            "duplicate spatial binding",
        ),
        (
            "let a = resources(x); let a = apply_spec(f, a); frame()",
            "duplicate spatial binding",
        ),
        (
            "let a = resources(x); let (b, c) = apply_spec(f, a); frame()",
            "one fresh hypothesis",
        ),
        (
            "let a = resources(x); let b = apply_spec(f, c); frame()",
            "unknown spatial hypothesis",
        ),
        (
            "let a = resources(x); let b = apply_spec(f(), a); frame()",
            "Rust function path",
        ),
        (
            "let a = resources(x); let b = apply_spec(f, a); frame(a)",
            "already consumed",
        ),
        (
            "let a = resources(x); let b = apply_spec(f, a); frame(b, b)",
            "already consumed",
        ),
        (
            "let a = resources(x); let (b, c) = apply_spec(f, a, a); frame()",
            "already consumed",
        ),
        (
            "let a = resources(x); let b = apply_spec(f, a); frame(); auto()",
            "apply_spec then frame",
        ),
    ] {
        let err = parse(script).unwrap_err().to_string();
        assert!(err.contains(diagnostic), "{script}: {err}");
    }
}

#[test]
fn checkpoints_keep_prior_facts_in_scope() {
    let source = "let h: proof!(x < 7) = auto();
        checkpoint!(owned::part(cells(s), i, x), owned::take);
        assert!(x + 1 <= 7, Int::next_le_of_lt(h));
        checkpoint!(owned::part(cells(s), i, x));";
    let steps = parse(source).unwrap();
    let Evidence::Checkpoint(c) = &steps[1].evidence else {
        panic!("missing checkpoint")
    };
    assert_eq!(c.members().count(), 2);
    let Evidence::Local(proof) = &steps[2].evidence else {
        panic!("missing cut")
    };
    assert_eq!(proof.premises, [0]);
    assert!(matches!(steps[3].evidence, Evidence::Checkpoint(_)));
    assert!(parse("checkpoint!(|g| owned::part(s, i, g));").is_err());
    assert!(parse("checkpoint!(owned::part(s, i, v), take);").is_err());
}
