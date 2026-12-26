#[svr_proof::module]
pub mod nesting {
    pub fn map<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        found: exists!(x: A, r(x)),
        step: fn(x: A, hx: proof!(r(x))) -> proof!(s(x)),
    ) -> exists!(x: A, s(x)) {
        let (a, ha) = found;
        (a, step(ha))
    }

    pub fn compose<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        t: fn(A) -> Prop,
        found: exists!(x: A, r(x)),
        first: fn(x: A, hx: proof!(r(x))) -> proof!(s(x)),
        second: fn(x: A, hx: proof!(s(x))) -> proof!(t(x)),
    ) -> exists!(x: A, t(x)) {
        let carry: fn(x: A, hx: proof!(r(x))) -> proof!(t(x)) = |x, hx| second(first(hx));
        map(found, carry)
    }
}
