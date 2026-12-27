#![cfg(feature = "language")]
#[path = "books/values.rs"]
mod values;
use alaya::language::{Profile, elaborate};

fn profile() -> Profile {
    // The SVR profile extends the standard syntax with disjunction.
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
    assert_eq!(values.programs.len(), 4);
    let unpack = &values.programs[1].1;
    assert_eq!(unpack.goal(), unpack.requires[0].1);
    let either = &values.programs[2].1;
    assert_eq!(either.goal(), either.requires[0].1);
}

#[test]
fn method_and_constructor_produce_identical_steps() {
    let lower = |body: &str| {
        let src = values::compare::BOOK.text.replace("ab.trans(bc)", body);
        serde_json::to_value(elaborate(&src, &profile(), &[]).unwrap()).unwrap()
    };
    assert_eq!(lower("ab.trans(bc)"), lower("Eq::trans(ab, bc)"));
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
