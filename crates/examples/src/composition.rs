#[svr_proof::module]
pub mod composition {
    #[theorem]
    #[requires(h, b == a)]
    #[ensures(a == b)]
    pub fn flip(a: Nat, b: Nat) {
        exact!(Eq::symm(h));
    }

    #[theorem]
    #[requires(h1, b == a)]
    #[requires(h2, b == c)]
    #[ensures(a == c)]
    pub fn chain(a: Nat, b: Nat, c: Nat, p: Prop) {
        #[using(h1, h2, flip)]
        exact!(Eq::trans(proof!(a == b, {
            if p {
                #[proof(h1)]
                let ab = flip(a, b);
                exact!(ab);
            } else {
                have!(ba, b == a, h1);
                exact!(Eq::symm(ba));
            }
        }), h2));
    }

    #[theorem]
    #[requires(h, p)]
    #[ensures(Forall(|x: Nat| Imp(x == x, p)))]
    pub fn lift(p: Prop) {
        exact!(forall(|x: Nat| imply(x == x, |eq| proof!(p, {
            assert!(x == x, eq);
            exact!(h);
        }))));
    }

    #[theorem]
    #[requires(found, Exists(|x: A| r(x)))]
    #[requires(hq, q)]
    #[ensures(And(Exists(|x: A| r(x)), q))]
    pub fn keep<A>(r: fn(A) -> Prop, q: Prop) {
        exact!(And::intro(proof!(|a: A| r(a), {
            return_proof!(found);
        }), hq));
    }

    #[theorem]
    #[using()]
    #[requires(h, p)]
    #[ensures(Forall(|n: Nat| And(p, n == n)))]
    pub fn under(p: Prop) {
        by_contract!(forall(|p: Prop| imply(p, |hp| forall(|n: Nat| {
            And::intro(proof!(p, {
                assert!(p, proof!(p, { exact!(hp); }));
                exact!(hp);
            }), proof!(n == n, { exact!(Eq::refl(n)); }))
        }))));
    }

    #[theorem]
    #[requires(h, Exists(|x: A| r(x)))]
    #[ensures(r(result))]
    pub fn abstract_value<A>(r: fn(A) -> Prop) -> A {
        return_proof!(proof!(|a: A| r(a), { return_proof!(h); }));
    }

    #[theorem]
    #[requires(h1, b == a)]
    #[requires(h2, b == c)]
    #[ensures(And(a == c, a == b))]
    pub fn calls(a: Nat, b: Nat, c: Nat) {
        #[theorem]
        #[ensures(a == b)]
        fn bridge() {
            #[using(h1, flip)]
            exact!(flip(a, b, h1));
        }
        #[using(bridge, h2)]
        exact!(And::intro(Eq::trans(bridge(), h2), bridge()));
    }

    #[theorem]
    #[using()]
    #[ensures(Imp(Forall(|a: A| Imp(r(a), s(a))), Forall(|a: A| Imp(r(a), s(a)))))]
    pub fn specialize_under<A>(r: fn(A) -> Prop, s: fn(A) -> Prop) {
        exact!(imply(Forall(|a: A| Imp(r(a), s(a))), |step| {
            forall(|a: A| imply(r(a), |ha| step(a, proof!(r(a), {
                exact!(ha);
            }))))
        }));
    }

    #[theorem]
    #[requires(split, Or(p, q))]
    #[requires(left, Imp(p, a == b))]
    #[requires(right, Imp(q, a == b))]
    #[requires(next, b == c)]
    #[ensures(a == c)]
    pub fn by_cases<A>(a: A, b: A, c: A, p: Prop, q: Prop) {
        exact!(Eq::trans(proof!(a == b, {
            #[proof(proof!(Or(p, q), { exact!(split); }))]
            match proof::or(p, q) {
                Left(hp) => exact!(left(hp)),
                Right(hq) => exact!(right(hq)),
            }
        }), next));
    }

    #[theorem]
    #[requires(yes, Imp(p, q))]
    #[requires(no, Imp(Imp(p, False), r))]
    #[requires(to_q, Imp(r, q))]
    #[ensures(q)]
    pub fn decide(p: Prop, q: Prop, r: Prop) {
        #[given(hp, hn)]
        if p {
            exact!(yes(hp));
        } else {
            exact!(to_q(no(hn)));
        }
    }
}
