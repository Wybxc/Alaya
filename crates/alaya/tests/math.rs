#![cfg(feature = "syntax")]

use alaya::{Catalog, Ty, math::Profile};
use syn::parse_quote;

#[test]
fn goal_rejects_equality_across_sorts() {
    #[alaya::goal]
    fn mixed(x: Int, y: Nat) -> Prop {
        x == y
    }
    assert!(mixed().is_err());
}

#[test]
fn abstract_members_typecheck_without_supplying_evidence() {
    let mut p = Profile::new(Catalog::standard());
    let member = parse_quote!(fn holds<A>(x: A, n: Nat) -> Prop);
    let sig = parse_quote!(fn ok(x: Int, n: Nat) -> Prop);
    let body = parse_quote!(Bound::holds::<Int>(x, n));
    assert!(p.definition_ast("Bound.ok", &sig, &body).is_err());
    p.declare_signature("Bound.holds", &member).unwrap();
    assert!(p.declare_signature("Bound.holds", &member).is_err());
    assert!(p.catalog.theorem("Bound.holds").is_err());
    let d = p.definition_ast("Bound.ok", &sig, &body).unwrap();
    assert_eq!(
        d,
        p.definition(
            "Bound.ok",
            "fn ok(x: Int, n: Nat) -> Prop { Bound::holds::<Int>(x, n) }"
        )
        .unwrap()
    );
    assert_eq!(d.args, [Ty::int(), Ty::nat()]);
    assert!(
        p.definition_ast("Bound.ok", &sig, &parse_quote!(Bound::holds::<Int>(n, x)))
            .is_err()
    );
    // The same result still needs a definition of the member in a fresh
    // verifier catalog. The declaration from the front end is insufficient.
    let mut verifier = Catalog::standard();
    assert!(verifier.declare(&d).is_err());
    verifier
        .declare(
            &p.definition(
                "Bound.holds",
                "fn holds<A>(x: A, n: Nat) -> Prop { x == x }",
            )
            .unwrap(),
        )
        .unwrap();
    verifier.declare(&d).unwrap();
}
