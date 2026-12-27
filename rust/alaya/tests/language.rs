#![cfg(feature = "language")]
#[path = "books/values.rs"]
mod values;
use alaya::language::{Profile, elaborate};

fn profile() -> Profile {
    // The standard proof language adds disjunction to the minimal catalog.
    let mut catalog = alaya::Catalog::standard();
    use alaya::Ty::Prop;
    catalog.constants.push(alaya::Constant {
        id: "Or".into(),
        params: 0,
        ty: Prop.arrow(Prop.arrow(Prop)),
    });
    Profile {
        catalog,
        families: vec![],
        covers: vec![],
        composition: vec![],
    }
}

#[test]
fn opaque_packages_and_disjunctions_do_not_require_a_choice() {
    let p = profile();
    let values = values::compare::BOOK.lower(&p, &[]).unwrap();
    let law = |id: &str| &values.programs.iter().find(|p| p.1.id == id).unwrap().1;
    let unpack = law("compare::unpack");
    assert_eq!(unpack.goal(), unpack.requires[0].1);
    let either = law("compare::either");
    assert_eq!(either.goal(), either.requires[0].1);
}

#[test]
fn method_and_constructor_produce_identical_steps() {
    let lower = |body: &str| {
        let src = format!(
            "#[alaya::module] mod eq {{ pub fn chain<A>(
                a: A, b: A, c: A, ab: proof!(a == b), bc: proof!(b == c)
            ) -> proof!(a == c) {{ {body} }} }}"
        );
        serde_json::to_value(elaborate(&src, &profile(), &[]).unwrap()).unwrap()
    };
    assert_eq!(lower("ab.trans(bc)"), lower("Eq::trans(ab, bc)"));
    let long = (0..8).fold("ab".to_string(), |e, _| {
        format!("{e}.trans(ab.symm()).trans(ab)")
    });
    let expanded = (0..8).fold("ab".to_string(), |e, _| {
        format!("Eq::trans(Eq::trans({e}, Eq::symm(ab)), ab)")
    });
    assert_eq!(
        lower(&format!("{long}.trans(bc)")),
        lower(&format!("Eq::trans({expanded}, bc)"))
    );
    assert_eq!(
        lower("bc.symm().trans(ab.symm()).symm()"),
        lower("Eq::symm(Eq::trans(Eq::symm(bc), Eq::symm(ab)))")
    );
}

#[test]
fn reject_implicit_contracts_and_unknown_methods() {
    let text = "#[alaya::module] mod bad { fn missing() {} }";
    assert!(
        elaborate(text, &profile(), &[])
            .unwrap_err()
            .contains("return evidence")
    );
    for bad in ["ab.trans()", "ab.trans::<A>(bc)", "ab.unknown(bc)"] {
        let src = values::compare::BOOK.text.replace("ab.trans(bc)", bad);
        assert!(elaborate(&src, &profile(), &[]).is_err());
    }
}
