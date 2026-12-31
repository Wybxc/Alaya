#![cfg(feature = "language")]
//! Resolution tests use proof-free public views. They inspect lowering
//! only. The Lean verifier independently checks every permission.
use alaya::language::{Book, Code, Interface, InterfaceExt, Law, Profile, elaborate};
use alaya::{Catalog, Theorem};

fn profile() -> Profile {
    Profile {
        interpretation: "tests/resolution".into(),
        ..Profile::new(Catalog::standard())
    }
}

#[test]
fn braces_preserve_conjunction_introduction_under_a_binder() {
    let p = profile();
    let evidence = |body: &str| {
        let source = format!(
            "#[alaya::module] mod m {{
                pub fn pair() -> proof!(Forall(|x: Int| x == x && x == x)) {{
                    forall(|x: Int| {body})
                }}
            }}"
        );
        let book = elaborate(&source, &p, &[]).unwrap();
        let Code::Ret(_, None, hint) = &book.programs[0].2 else {
            panic!("a proof pair should use the surrounding conjunction");
        };
        serde_json::to_value(&hint.2).unwrap()
    };
    let pair = "(Eq::refl(x), Eq::refl(x))";
    assert_eq!(evidence(pair), evidence(&format!("{{ {pair} }}")));
}

#[test]
fn lexical_math_is_specialized_before_publication_without_capturing_binders() {
    let p = profile();
    let explicit = "#[alaya::module] mod m {
        pub fn law(y: Int, h: proof!(Forall(|z: Int| y <= z))) -> proof!(Forall(|z: Int| y <= z)) { h }
        pub fn chain(xs: List<Int>, ys: List<Int>) -> proof!(
            reverse(append(xs, ys)) == reverse(append(xs, ys))
        ) { Eq::refl(reverse(append(xs, ys))) }
    }";
    let short = "#[alaya::module] mod m {
        #[logic] fn lower(x: Int) -> Prop { Forall(|y: Int| x.le(y)) }
        #[logic] fn join<A>(a: List<A>, b: List<A>) -> List<A> { a.append(b) }
        #[logic] fn pass<A>(x: A) -> A { x }
        pub fn law(y: Int, h: proof!(lower(y))) -> proof!(lower(y)) { h }
        pub fn chain(xs: List<Int>, ys: List<Int>) -> proof!(
            pass(join(xs, ys)).reverse() == xs.append(ys).reverse::<Int>()
        ) {
            #[logic] fn flip<A>(a: List<A>, b: List<A>) -> List<A> { join(a, b).reverse() }
            let both = xs.append(ys).reverse();
            let same: proof!(flip(xs, ys) == both) = Eq::refl(both);
            same
        }
    }";
    let a = elaborate(explicit, &p, &[]).unwrap();
    let b = elaborate(short, &p, &[]).unwrap();
    let imports = |book: &Book| {
        Interface::from_book(&p, book, vec![], &[])
            .unwrap()
            .import(&mut p.clone())
            .unwrap()
            .iter()
            .map(Law::statement)
            .collect::<Vec<_>>()
    };
    assert_eq!(imports(&a), imports(&b));
}

#[test]
fn math_bindings_are_checked_at_definition_and_scoped_to_their_block() {
    let p = profile();
    for body in [
        "#[logic] fn bad(a: Int) -> Nat { a }",
        "#[logic] fn bad(a: Int) -> Int { bad(a) }",
        "#[logic] pub fn bad(a: Int) -> Int { a }",
        "#[logic] fn bad() -> Int { x }",
        "let bad = xs.cons(x);",
        "let bad = xs.reverse::<Nat>();",
        "let bad = x.reverse();",
    ] {
        let source = format!(
            "#[alaya::module] mod m {{
            pub fn law(x: Int, xs: List<Int>) -> proof!(x == x) {{ {body} Eq::refl(x) }}
        }}"
        );
        assert!(elaborate(&source, &p, &[]).is_err(), "{body}");
    }
    let leaked = "#[alaya::module] mod m {
        pub fn law(x: Int) -> proof!(x == x) {
            let same: proof!(x == x) = {
                #[logic] fn inner(a: Int) -> Int { a }
                Eq::refl(inner(x))
            };
            let bad = inner(x);
            same
        }
    }";
    let err = elaborate(leaked, &p, &[]).unwrap_err();
    assert!(err.contains("unknown value inner"), "{err}");
}

fn library(p: &mut Profile, module: &str) -> Law {
    let text = format!(
        "#[alaya::module] pub mod {module} {{
            pub fn step(p: Prop, h: proof!(p)) -> proof!(p) {{ h }}
        }}"
    );
    let book = elaborate(&text, p, &[]).unwrap();
    Interface::from_book(p, &book, vec![], &[])
        .unwrap()
        .import(p)
        .unwrap()
        .remove(0)
}

fn client(profile: &Profile, laws: &[Law], permitted: &str, body: &str) -> Result<Book, String> {
    let text = format!(
        "#[alaya::module] pub mod client {{
            #[using(h, {permitted})]
            pub fn take(p: Prop, q: Prop, h: proof!(p)) -> proof!(p) {{ {body} }}
        }}"
    );
    elaborate(&text, profile, laws)
}

fn check_rule(book: &Book, name: &str) {
    let Code::Restrict(_, mask, code) = &book.programs.last().unwrap().2 else {
        panic!("missing lexical policy")
    };
    assert_eq!(mask, &["h", name]);
    let Code::Ret(_, None, hint) = code.as_ref() else {
        panic!("expected a direct result")
    };
    let proof = serde_json::to_string(&hint.2).unwrap();
    assert!(proof.contains(&format!("\"{name}\"")), "{proof}");
}

#[test]
fn import_order_and_permissions_never_choose_an_overload() {
    let mut p = profile();
    let mut laws = [library(&mut p, "left"), library(&mut p, "right")];
    // The type of the supplied evidence would rule out the second
    // choice. That still does not make it a resolution mechanism.
    let mut different = laws.clone();
    different[1].requires.clear();
    let error = client(&p, &different, "left::step", "step(h)").unwrap_err();
    assert!(error.contains("ambiguous step"), "{error}");
    for _ in 0..2 {
        for (permit, call) in [
            ("step", "left::step(h)"),
            ("right::step", "step(h)"),
            (
                "left::step",
                "let f: fn(x: Prop, hx: proof!(x)) -> proof!(x) = step; f(h)",
            ),
        ] {
            let error = client(&p, &laws, permit, call).unwrap_err();
            assert!(
                error.contains("ambiguous step")
                    && error.contains("left::step")
                    && error.contains("right::step"),
                "{error}"
            );
        }
        for name in ["left::step", "right::step"] {
            check_rule(
                &client(&p, &laws, name, &format!("{name}(h)")).unwrap(),
                name,
            );
        }
        check_rule(
            &client(&p, &laws[..1], "step", "step(h)").unwrap(),
            &laws[0].id,
        );
        laws.reverse();
    }
}

#[test]
fn registered_and_imported_short_names_compete() {
    let mut p = profile();
    let law = library(&mut p, "left");
    p.catalog.rules.push(Theorem {
        id: "Other.step".into(),
        params: 0,
        statement: law.statement(),
    });
    let laws = [law];
    let error = client(&p, &laws, "left::step", "step(h)").unwrap_err();
    assert!(
        error.contains("ambiguous step") && error.contains("Other.step"),
        "{error}"
    );
    check_rule(
        &client(&p, &laws, "Other::step", "Other::step(h)").unwrap(),
        "Other.step",
    );
    check_rule(
        &client(&p, &laws, "left::step", "left::step(h)").unwrap(),
        "left::step",
    );
    // Two distinct logical identifiers with the same Rust path.
    p.catalog.rules.last_mut().unwrap().id = "left.step".into();
    let error = client(&p, &laws, "left::step", "left::step(h)").unwrap_err();
    assert!(error.contains("ambiguous"), "{error}");
}

#[test]
fn lexical_functions_precede_imports_and_fresh_binders_stay_distinct() {
    let mut p = profile();
    let laws = [library(&mut p, "left"), library(&mut p, "right")];
    let mut lookalike = laws.clone();
    lookalike[0].id = "client::take::step".to_owned();
    let error = client(&p, &lookalike, "right::step", "step(h)").unwrap_err();
    assert!(error.contains("ambiguous step"), "{error}");
    let book = elaborate(
        "#[alaya::module] pub mod client {
            fn step(p: Prop, h: proof!(p)) -> proof!(p) { h }
            #[using(h, step)]
            pub fn take(p: Prop, q: Prop, h: proof!(p)) -> proof!(p) { step(h) }
        }",
        &p,
        &laws,
    )
    .unwrap();
    check_rule(&book, "client::step");
    let local = "fn step(hp: proof!(p)) -> proof!(p) { hp }";
    client(&p, &laws, "left::step", &format!("{local} step(h)")).unwrap();
    for body in [
        format!("{local} let step = h; step"),
        format!("{local} let step = p; h"),
        format!("let step = h; {local} h"),
        format!("let step = p; {local} h"),
    ] {
        let err = client(&p, &laws, "left::step", &body).unwrap_err();
        assert!(err.contains("step") && err.contains("scope"), "{err}");
    }
}

// The constructor aliases come from an open signature, including
// user-chosen names that need not be capitalizations of constant IDs.
fn labeled() -> Profile {
    use alaya::language::{Constructor, Family};
    let mut p = profile();
    let base = |id: &str| Constructor {
        id: id.into(),
        label: "Base".into(),
        fields: 0,
        recursive: vec![],
    };
    p.families = vec![
        Family {
            id: "Nat".into(),
            principle: "Nat.induction".into(),
            cases: vec![
                base("Nat.zero"),
                Constructor {
                    id: "Nat.succ".into(),
                    label: "Next".into(),
                    fields: 1,
                    recursive: vec![0],
                },
            ],
        },
        Family {
            id: "Bool".into(),
            principle: "Bool.induction".into(),
            cases: vec![base("Bool.false")],
        },
    ];
    p
}

fn data_script(p: &Profile, conclusion: &str, body: &str) -> Result<Book, String> {
    elaborate(
        &format!(
            "#[alaya::module] pub mod names {{
            pub fn example(n: Nat) -> proof!({conclusion}) {{ {body} }}
        }}"
        ),
        p,
        &[],
    )
}

#[test]
fn constructor_labels_resolve_before_types_or_search() {
    let mut p = labeled();
    for _ in 0..2 {
        let bad = data_script(&p, "Base == 0", "Eq::refl(Nat::Base)").unwrap_err();
        assert!(bad.contains("ambiguous constructor Base"), "{bad}");
        let one = data_script(&p, "Next(Nat::Base) == Nat::Next(0)", "Eq::refl(Next(0))").unwrap();
        let two = data_script(&p, "succ(Nat::zero) == Nat::succ(0)", "Eq::refl(succ(0))").unwrap();
        assert_eq!(one.programs[0].1.statement(), two.programs[0].1.statement());
        p.families.reverse();
    }
    p.families[0].cases[0].id = "foreign.zero".into();
    let err = data_script(&p, "Nat::Base == 0", "Eq::refl(0)").unwrap_err();
    assert!(err.contains("missing constructor signature"), "{err}");
}

#[test]
fn a_pattern_is_qualified_by_the_matching_family_only() {
    let p = labeled();
    let cases = "match n {
        Nat::Base => Eq::refl(Nat::Base),
        Nat::Next(k) => Eq::refl(Next(k)),
    }";
    let short = cases
        .replace("Nat::Base =>", "Base =>")
        .replace("Nat::Next(k)", "Next(k)");
    for body in [&short, cases] {
        let direct = data_script(&p, "n == n", body).unwrap();
        assert_eq!(direct.programs[0].1.decreases, None);
        let recursive = body.replace(
            "Eq::refl(Next(k))",
            "{ let ih = example(k); Eq::refl(Next(k)) }",
        );
        let induction = data_script(&p, "n == n", &recursive).unwrap();
        assert_eq!(induction.programs[0].1.decreases, Some(0));
    }
    for wrong in ["Bool::Base", "Other::Base"] {
        let bad = cases.replace("Nat::Base =>", &format!("{wrong} =>"));
        let err = data_script(&p, "n == n", &bad).unwrap_err();
        assert!(err.contains("qualifier differs"), "{err}");
    }
    let err = data_script(
        &p,
        "n == n",
        &cases.replace("Nat::Next(k)", "Nat::Next(k,m)"),
    )
    .unwrap_err();
    assert!(err.contains("wrong pattern arity"), "{err}");
}

#[test]
fn rejected_imports_do_not_leak_definitions_or_override_the_model() {
    use alaya::{Definition, Term, Ty};
    let mut base = profile();
    let book = elaborate(
        "#[alaya::module] mod m { pub fn id(p: Prop, h: proof!(p)) -> proof!(p) { h } }",
        &base,
        &[],
    )
    .unwrap();
    let decl = Definition::new("m.p", 0, vec![], Ty::Prop, Term::symbol("True"));
    let header = Interface::from_book(&base, &book, vec![decl], &[]).unwrap();
    assert_eq!(header.profile, base.interpretation);
    let original = serde_json::to_value(&base.catalog).unwrap();
    let mut bad = header.clone();
    bad.laws[0].ensures = Term::nat(1);
    assert!(bad.import(&mut base).is_err());
    assert_eq!(serde_json::to_value(&base.catalog).unwrap(), original);
    bad = header.clone();
    bad.profile = "other-interpretation".into();
    assert!(bad.import(&mut base).is_err());
    bad = header.clone();
    bad.strategies.push("m::id".into());
    assert!(bad.import(&mut base).is_err());
    bad = header.clone();
    bad.laws[0].id = "m::hidden::id".into();
    assert!(bad.import(&mut base).is_err());
    // Without atomic imports this legitimate retry sees a duplicate m.p.
    assert_eq!(header.import(&mut base).unwrap(), header.laws);
}
