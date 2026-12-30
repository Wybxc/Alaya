use alaya_ir::{
    Builder, Certificate, Inference, ProofScope, ROOT, Term, Ty,
    archive::{Archive, Entry},
    program::{Book, Code, Hint, Law, Program, Subproof},
    requests::Evidence,
};
use serde_json::{from_value, json, to_value};

#[test]
fn scope_tags_select_a_type_or_a_term() {
    let mut builder = Builder::default();
    let var = builder.variable(ROOT, Ty::int());
    let fact = builder.assume(var, Term::symbol("True"));
    let end = builder.step(fact, Inference::Hyp(0));
    let certificate = builder.finish(end);
    let data = to_value(&certificate).unwrap();
    assert_eq!(data["scopes"][0], json!([0, "var", Ty::int()]));
    assert_eq!(
        data["scopes"][1],
        json!([1, "assume", Term::symbol("True")])
    );
    assert_eq!(Certificate::decode(&data.to_string()).unwrap(), certificate);
    for malformed in [
        json!([0, "assume", Ty::int()]),
        json!([0, "var", Term::symbol("True")]),
        json!([0, "external", Ty::int()]),
        json!([0, "var", Ty::int(), null]),
    ] {
        assert!(from_value::<ProofScope>(malformed).is_err());
    }
}

fn law(id: &str) -> Law {
    Law {
        id: id.into(),
        params: 0,
        args: vec![],
        requires: vec![],
        result: None,
        ensures: Term::symbol("True"),
        decreases: None,
    }
}

#[test]
fn archives_preserve_programs_and_reuse_only_matching_evidence() {
    let at = (3, 4);
    let mut hint = Hint::default();
    hint.3.push(Subproof(
        at,
        law("lemma"),
        Box::new(Code::Conclude(at, Hint::default())),
    ));
    hint.4.push((0, at));
    assert!(to_value(&hint).is_err());
    let code = Code::Conclude(at, hint).attach();
    let book = Book {
        format: "alaya/proof/1".into(),
        module: "spec".into(),
        exports: vec!["law".into()],
        programs: vec![Program(at, law("law"), code)],
    };
    let entry = Entry {
        imports: vec![],
        without: vec![],
        interface: None,
        implements: None,
        definitions: vec![],
        program: book,
        evidence: None,
    };
    let mut proposal = Archive {
        format: Archive::FORMAT.into(),
        modules: vec![entry],
    };
    let mut saved = proposal.clone();
    saved.submit(Evidence::default()).unwrap();
    let decoded: Archive = from_value(to_value(&saved).unwrap()).unwrap();
    assert_eq!(decoded, saved);
    assert_eq!(decoded.modules[0].program.hole_site(at, 0, 0), None);
    let mut stale = proposal.clone();
    stale.modules[0].program.exports.clear();
    stale.recover(decoded.clone());
    assert!(stale.modules[0].evidence.is_none());
    proposal.recover(decoded);
    assert_eq!(proposal, saved);
}

#[test]
fn machine_bounds_use_checked_binary_digits() {
    let db = alaya_ir::Catalog::standard();
    for n in [0, 8, 9, 10, 202409239, 1 << 32, 1 << 63, u64::MAX] {
        let t = Term::nat(n);
        assert_eq!(db.infer(0, &[], &t).unwrap(), Ty::nat());
        assert_eq!(t.numeral(), Some(i128::from(n)));
        let mut prefix = &t;
        let mut digits = 0;
        while let Term::App(_, x) = prefix {
            prefix = x;
            digits += 1;
        }
        assert!(digits <= u64::BITS + 8);
    }
    for n in [i64::MIN, -1, 0, 9, i64::MAX] {
        let t = Term::int(n);
        assert_eq!(db.infer(0, &[], &t).unwrap(), Ty::int());
        assert_eq!(t.numeral(), Some(i128::from(n)));
    }
    assert_eq!(
        Term::symbol("Nat.twicePlusTwo")
            .app(Term::nat(u64::MAX))
            .numeral(),
        None
    );
    assert_eq!(
        Term::symbol("Nat.twicePlusOne").app(Term::Var(0)).numeral(),
        None
    );
}
