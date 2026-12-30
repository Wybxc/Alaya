//! Check the shared wire fixtures with an independent Rust producer.
use alaya::{Catalog, Term, Ty};
use std::{fs, path::Path};

mod surface {
    use alaya::{goal, logic};
    #[logic]
    pub fn even(n: Int) -> Prop {
        exists(|k: Int| n == 2 * k)
    }

    pub mod naturals {
        use super::*;

        #[logic]
        pub fn even(n: Nat) -> Prop {
            exists(|k: Nat| n == 2 * k)
        }

        #[goal(definitions(even))]
        pub fn double_is_even(n: Nat) -> Prop {
            even(2 * n)
        }
    }

    #[logic]
    pub fn mapped() -> List<Bool> {
        List::map::<Nat, Bool>(Nat::evenB, cons(0, cons(1, cons(2, List::nil))))
    }

    #[goal]
    pub fn assoc_statement<A>(xs: List<A>, ys: List<A>, zs: List<A>) -> Prop {
        append(append(xs, ys), zs) == append(xs, append(ys, zs))
    }
}
mod handwritten {
    use alaya::{Claim, Definition, Term, Ty};
    pub fn assoc(a: &Ty, xs: Term) -> Term {
        let list = Ty::list(a.clone());
        let app = |x, y| Term::append(a.clone(), x, y);
        let x = xs.shift(2).expect("the example uses small indices");
        let y = Term::Var(1);
        let z = Term::Var(0);
        Term::all(
            list.clone(),
            Term::all(
                list.clone(),
                Term::eq(
                    list,
                    app(app(x.clone(), y.clone()), z.clone()),
                    app(x, app(y, z)),
                ),
            ),
        )
    }

    pub fn statement(a: &Ty) -> Term {
        Term::all(Ty::list(a.clone()), assoc(a, Term::Var(0)))
    }

    pub fn even(ty: Ty) -> Definition {
        let (mul, two) = if ty == Ty::int() {
            ("Int.mul", Term::int(2))
        } else {
            ("Nat.mul", Term::nat(2))
        };
        Definition::new(
            "even",
            0,
            vec![ty.clone()],
            Ty::Prop,
            Term::exists(
                ty.clone(),
                Term::eq(ty, Term::Var(1), Term::binary(mul, two, Term::Var(0))),
            ),
        )
    }

    pub fn double_even(ty: Ty) -> Claim {
        let f = even(ty.clone());
        let (mul, two) = if ty == Ty::int() {
            ("Int.mul", Term::int(2))
        } else {
            ("Nat.mul", Term::nat(2))
        };
        let x = Term::binary(mul, two, Term::Var(0));
        Claim::new("double_is_even", Term::all(ty, f.call([], [x]))).with(f)
    }
}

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
    assert_eq!(handwritten::statement(&Ty::Param(0)), raw("assoc.json"));
    let assoc = surface::assoc_statement().unwrap();
    assert_eq!(assoc.params, 1);
    assert_eq!(assoc.statement, raw("assoc.json"));
    assert_eq!(surface::even().unwrap(), handwritten::even(Ty::int()));
    assert_eq!(
        surface::naturals::even().unwrap(),
        handwritten::even(Ty::nat())
    );
    assert_eq!(
        surface::naturals::double_is_even().unwrap().statement,
        handwritten::double_even(Ty::nat()).target
    );
    let sample = raw("map.json");
    assert_eq!(surface::mapped().unwrap().body, sample);
    assert_eq!(db.infer(0, &[], &sample).unwrap(), Ty::list(Ty::bool()));
    assert!(db.infer(0, &[], &raw("bad-map.json")).is_err());
    let f = handwritten::even(Ty::nat());
    assert_eq!(Term::lam(Ty::nat(), f.body), raw("even.json"));
}
