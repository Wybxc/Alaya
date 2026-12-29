#![cfg(feature = "language")]
use alaya::language::{Profile, elaborate};

#[alaya::module]
mod local {
    pub fn pass(p: Prop, h: proof!(p)) -> proof!(p) {
        h
    }
}

mod inner {
    #[alaya::module]
    pub mod local {
        pub fn pair(p: Prop, q: Prop, a: proof!(p), b: proof!(q)) -> proof!(And(p, q)) {
            (a, b)
        }
    }
}

#[test]
fn proof_modules_share_a_rust_file_but_keep_separate_scopes() {
    let p = profile();
    let outer = local::BOOK.lower(&p, &[]).unwrap();
    let nested = inner::local::BOOK.lower(&p, &[]).unwrap();
    assert_eq!(outer.exports, ["local::pass"]);
    assert_eq!(nested.exports, ["local::pair"]);
}

fn profile() -> Profile {
    // The standard proof language adds disjunction to the minimal catalog.
    let mut catalog = alaya::Catalog::standard();
    use alaya::Ty::Prop;
    catalog.constants.push(alaya::Constant {
        id: "Or".into(),
        params: 0,
        ty: Prop.arrow(Prop.arrow(Prop)),
    });
    Profile::new(catalog)
}

#[test]
fn opaque_packages_and_disjunctions_do_not_require_a_choice() {
    let p = profile();
    let values = elaborate(
        "#[alaya::module] mod opaque {
            pub fn preserve<A>(p: fn(A) -> Prop, h: exists!(i: A, p(i))) -> exists!(i: A, p(i)) { h }
            pub fn disj(a: Prop, b: Prop, h: proof!(a || b)) -> proof!(a || b) { h }
        }",
        &p,
        &[],
    ).unwrap();
    let law = |id: &str| &values.programs.iter().find(|p| p.1.id == id).unwrap().1;
    let unpack = law("opaque::preserve");
    assert_eq!(unpack.goal(), unpack.requires[0].1);
    let either = law("opaque::disj");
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
        let src = format!(
            "#[alaya::module] mod bad {{ fn trans<A>(
                a: A, b: A, c: A, ab: proof!(a == b), bc: proof!(b == c)
            ) -> proof!(a == c) {{ {bad} }} }}"
        );
        assert!(elaborate(&src, &profile(), &[]).is_err());
    }
}

mod bounds {
    use alaya::{goal, logic};

    #[logic(id = "bounds.inside")]
    pub fn inside(n: Int) -> Prop {
        n >= -3 && 4i64 > n
    }
    #[goal(definitions(inside))]
    pub fn range(n: Int) -> Prop {
        Imp(-3 <= n && n < 4, inside(n))
    }

    #[alaya::module(definitions(self::inside))]
    pub mod check {
        pub fn range(n: Int, h: proof!(-3 <= n && n < 4)) -> proof!(bounds::inside(n)) {
            unfold(inside, h)
        }
        pub fn body(n: Int, h: proof!(-3 <= n && n < 4)) -> proof!(-3 <= n && n < 4) {
            h
        }
    }
}

#[test]
fn descriptors_and_proofs_resolve_the_same_mathematics() {
    use alaya::{Term, Ty};
    let def = bounds::inside().unwrap();
    let predicate = Term::and(
        Term::binary("Int.le", Term::int(-3), Term::Var(0)),
        Term::binary("Int.lt", Term::Var(0), Term::int(4)),
    );
    assert_eq!(def.body, predicate);
    let p = profile();
    let source = bounds::check::BOOK;
    let (book, definitions) = source.lower_with_definitions(&p, &[]).unwrap();
    assert_eq!(definitions, [def]);
    assert_eq!(
        book.programs[0].1.statement(),
        bounds::range().unwrap().statement
    );
    assert_eq!(
        book.programs[1].1.statement(),
        Term::all(Ty::int(), Term::imp(predicate.clone(), predicate))
    );

    // Loading the book did not make its private vocabulary ambient.
    assert!(
        p.goal("range", "fn range(n: Int) -> Prop { inside(n) }")
            .is_err()
    );
    assert!(elaborate(source.text, &p, &[]).is_err());
}

#[test]
fn recursive_factories_fail_before_they_can_reenter_each_other() {
    #[alaya::logic(definitions(second))]
    fn first(n: Int) -> Prop {
        second(n)
    }
    #[alaya::logic(definitions(first))]
    fn second(n: Int) -> Prop {
        first(n)
    }
    assert!(
        first()
            .unwrap_err()
            .contains("cyclic mathematical definition first")
    );
    assert!(
        second()
            .unwrap_err()
            .contains("cyclic mathematical definition second")
    );
}

#[test]
fn declaration_binders_do_not_capture_locals_or_admit_machine_types() {
    use alaya::{Term, Ty, goal, logic};

    #[goal]
    fn shadow(n: Int) -> Prop {
        exists(|n: Nat| n == 1u64)
    }
    #[logic]
    fn machine(n: i64) -> Int {
        n
    }
    assert_eq!(
        shadow().unwrap().statement,
        Term::all(
            Ty::int(),
            Term::exists(Ty::nat(), Term::eq(Ty::nat(), Term::Var(0), Term::nat(1)))
        )
    );
    assert!(machine().unwrap_err().contains("unknown type i64"));
    let p = profile();
    for bad in ["-1u64", "-9223372036854775809", "9u32", "p != 0"] {
        let src = format!("fn invalid(p: Int) -> Int {{ {bad} }}");
        assert!(p.definition("invalid", &src).is_err(), "{bad}");
    }
}
