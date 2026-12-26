#[svr_proof::module]
pub mod witness {
    #[theorem]
    #[using()]
    #[ensures(Forall(|p: Prop| Imp(p, p)))]
    pub fn identity() {
        by_contract!(forall(|p: Prop| imply(p, |h| h)));
    }

    #[theorem]
    #[using()]
    #[requires(eq, x == y)]
    #[ensures(y == x)]
    pub fn symmetry<A>(x: A, y: A) {
        by_contract!(forall(|a: A| forall(|b: A| imply(a == b, |h| Eq::symm(h)))));
    }

    // No A in scope. This proof supplies existence without manufacturing
    // an A, selecting a term, or returning a Rust runtime value.
    #[theorem]
    #[using(h)]
    #[requires(h, Exists(|a: A| r(a)))]
    #[ensures(r(result))]
    pub fn unpack<A>(r: fn(A) -> Prop) -> A {
        return_proof!(h);
    }

    // The continuation must work for every abstract value provided by
    // unpack. Its postcondition and the result share the name a.
    #[theorem]
    #[requires(found, Exists(|a: A| r(a)))]
    #[requires(step, Forall(|a: A| Imp(r(a), s(a))))]
    #[ensures(s(result))]
    pub fn map<A>(r: fn(A) -> Prop, s: fn(A) -> Prop) -> A {
        #[using(found)]
        #[proof(found)]
        let a = unpack(r);
        #[using(a, step)]
        #[proof(modus_ponens(specialize(step, a), a))]
        return a;
    }

    #[theorem]
    #[using()]
    #[requires(h, Exists(|a: A| And(r(a), s(a))))]
    #[ensures(And(r(result), s(result)))]
    pub fn together<A>(r: fn(A) -> Prop, s: fn(A) -> Prop) -> A {
        by_contract!(forall(|r: fn(A) -> Prop| forall(|s: fn(A) -> Prop| {
            imply(Exists(|a: A| And(r(a), s(a))), |both| both)
        })));
    }
}
