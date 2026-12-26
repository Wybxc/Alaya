#[svr_proof::module]
pub mod functions {
    pub fn map<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        found: exists!(a: A, r(a)),
        step: fn(x: A, hx: proof!(r(x))) -> proof!(s(x)),
    ) -> exists!(a: A, s(a)) {
        let (a, ha) = found;
        let hs = step(a, ha);
        (a, hs)
    }
}
