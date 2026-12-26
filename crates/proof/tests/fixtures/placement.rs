#[svr_proof::module]
pub mod placement {
    pub fn pointwise<A>(
        f: fn(A) -> A,
        g: fn(A) -> A,
        h: fn(A) -> A,
        step: fn(i: A) -> proof!(g(i) == h(i)),
    ) -> fn(i: A) -> proof!(f(g(i)) == f(h(i))) {
        |i| Eq::lift(step())
    }

    pub fn one_slot<A>(
        f: fn(A, A) -> A,
        a: A,
        b: A,
        ab: proof!(a == b),
    ) -> proof!(f(a, a) == f(b, b)) {
        Eq::lift(ab, { ab })
    }

    pub fn choose<A>(
        f: fn(A) -> A,
        a: A,
        b: A,
        ab: proof!(a == b),
        copy: fn(x: A, y: A, h: proof!(x == y)) -> proof!(x == y),
    ) -> proof!(f(a) == f(b)) {
        Eq::lift(copy(ab))
    }
}
