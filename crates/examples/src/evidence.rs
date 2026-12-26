#[svr_proof::module]
pub mod evidence {
    #[theorem]
    #[requires(ab, a == b)]
    #[requires(bc, b == c)]
    #[using(ab, bc)]
    #[ensures(a == c)]
    pub fn chain(a: Nat, b: Nat, c: Nat) {
        exact!(Eq::trans(ab, bc));
    }

    #[theorem]
    #[requires(h, p)]
    #[requires(step, Imp(p, q))]
    #[ensures(q)]
    pub fn apply(p: Prop, q: Prop) {
        exact!(modus_ponens(step, h));
    }

    #[theorem]
    #[requires(ab, a == b)]
    #[requires(bc, b == c)]
    #[ensures(f(c) == f(a))]
    pub fn map_back<A, B>(f: fn(A) -> B, a: A, b: A, c: A) {
        let start = a;
        have!(ac, start == c, Eq::trans(ab, bc));
        assert!(c == start, Eq::symm(ac));
        exact!(Eq::congr(Eq::refl(f), Eq::symm(ac)));
    }

    #[theorem]
    #[requires(h, p)]
    #[ensures(Forall(|x: Nat| Imp(x == x, p)))]
    pub fn lift(p: Prop) {
        exact!({
            let outer = h;
            forall(|x: Nat| {
                let fixed = weaken(outer);
                imply(x == x, |equal| weaken(fixed))
            })
        });
    }

    #[theorem]
    #[requires(found, Exists(|n: Nat| And(test(n), q)))]
    #[ensures(q)]
    pub fn forget(test: fn(Nat) -> Prop, q: Prop) {
        exact!(Exists::elim(
            found,
            forall(|n: Nat| imply(And(test(n), q), |both| And::right(both))),
            q
        ));
    }

    #[theorem]
    #[requires(pq, And(p, q))]
    #[ensures(And(q, p))]
    pub fn swap(p: Prop, q: Prop) {
        exact!(And::intro(And::right(pq), And::left(pq)));
    }

    #[theorem]
    #[requires(p, test(n))]
    #[ensures(Exists(|x: Nat| test(x)))]
    pub fn package(n: Nat, test: fn(Nat) -> Prop) {
        exact!(Exists::intro(Exists(|x: Nat| test(x)), n, p));
    }

    #[theorem]
    #[requires(h, Forall(|n: Nat| f(n) == g(n)))]
    #[ensures((|x: Nat| f(x)) == (|x: Nat| g(x)))]
    pub fn pointwise(f: fn(Nat) -> Int, g: fn(Nat) -> Int) {
        exact!(funext(|n: Nat| specialize(h, n)));
    }

    #[theorem]
    #[requires(ab, a <= b)]
    #[requires(bc, b <= c)]
    #[ensures(And(a <= c, b <= c))]
    pub fn climb(a: Int, b: Int, c: Int) {
        #[proof(ab, bc)]
        let ac = Int::le_trans(a, b, c);
        show!(And(a <= c, b <= c), And::intro(ac, bc));
    }

    #[theorem]
    #[ensures(start < result)]
    pub fn next(start: Int) -> Int {
        #[using(Int::lt_add_one)]
        #[proof(instantiate(Int::lt_add_one, start))]
        return start + 1;
    }

    #[theorem]
    #[requires(h, (|x: Nat| x)(a) == b)]
    #[ensures(a == b)]
    pub fn reduce(a: Nat, b: Nat) {
        exact!(normalize(h, 8));
    }

    #[theorem]
    #[requires(choice, Or(p, q))]
    #[requires(left, Imp(p, r))]
    #[requires(right, Imp(q, r))]
    #[ensures(And(r, Or(p, q)))]
    pub fn cases(p: Prop, q: Prop, r: Prop) {
        #[proof(choice)]
        match proof::or(p, q) {
            Left => exact!(And::intro(modus_ponens(left, premise(0)), choice)),
            Right => exact!(And::intro(modus_ponens(right, premise(0)), choice)),
        }
    }

    #[theorem]
    #[requires(ab, a == b)]
    #[requires(bc, b == c)]
    #[ensures(c == a)]
    pub fn backwards<T>(a: T, b: T, c: T) {
        calc! {
            #[proof(Eq::symm(bc))]
            c == b;
            #[proof(Eq::symm(ab))]
            b == a;
        }
    }
}
