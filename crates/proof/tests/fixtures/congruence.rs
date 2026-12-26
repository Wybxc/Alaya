#[svr_proof::module]
pub mod congruence {
    pub fn repeat<A>(
        f: fn(A, A) -> A,
        a: A,
        b: A,
        ab: proof!(a == b),
    ) -> proof!(f(a, a) == f(b, b)) {
        Eq::lift(ab, ab)
    }

    pub fn beneath<A>(a: A, b: A, ab: proof!(a == b)) -> fn(f: fn(A) -> A) -> proof!(f(a) == f(b)) {
        |f| Eq::lift(ab)
    }
}
