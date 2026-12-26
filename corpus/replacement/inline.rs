#[svr_proof::module]
pub mod replacement {
    #[using(found, first, second)]
    pub fn compose<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        t: fn(A) -> Prop,
        found: exists!(x: A, r(x)),
        first: fn(x: A, h: proof!(r(x))) -> proof!(s(x)),
        second: fn(x: A, h: proof!(s(x))) -> proof!(t(x)),
    ) -> exists!(x: A, t(x)) {
        let (a, ha) = found;
        let ht: proof!(t(a)) = {
            // Both implications apply to the same witness.
            second(first(ha))
        };
        (a, ht)
    }
}
