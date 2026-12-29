//! Check the shared wire fixtures with an independent Rust producer.
use alaya::{Catalog, Term, Ty};
use std::{fs, path::Path};
use strategies::lists;

#[test]
fn rust_and_lean_share_inputs() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/wire");
    let db = Catalog::standard();
    for p in fs::read_dir(&fixtures).unwrap() {
        let input = fs::read_to_string(p.unwrap().path()).unwrap();
        let (n, t) = Term::decode(&input).unwrap();
        assert_eq!(t.encode(n).unwrap(), input.trim());
    }
    let raw = |name: &str| {
        Term::decode(&fs::read_to_string(fixtures.join(name)).unwrap())
            .unwrap()
            .1
    };
    assert_eq!(lists::statement(&Ty::Param(0)), raw("assoc.json"));
    use strategies::{arithmetic, surface};
    let assoc = surface::assoc_statement().unwrap();
    assert_eq!(assoc.params, 1);
    assert_eq!(assoc.statement, raw("assoc.json"));
    assert_eq!(surface::even().unwrap(), arithmetic::even(Ty::int()));
    assert_eq!(
        surface::naturals::even().unwrap(),
        arithmetic::even(Ty::nat())
    );
    assert_eq!(
        surface::naturals::double_is_even().unwrap().statement,
        arithmetic::double_even(Ty::nat()).target
    );
    let sample = raw("map.json");
    assert_eq!(surface::mapped().unwrap().body, sample);
    assert_eq!(db.infer(0, &[], &sample).unwrap(), Ty::list(Ty::bool()));
    assert!(db.infer(0, &[], &raw("bad-map.json")).is_err());
    let f = strategies::arithmetic::even(Ty::nat());
    assert_eq!(Term::lam(Ty::nat(), f.body), raw("even.json"));
}
