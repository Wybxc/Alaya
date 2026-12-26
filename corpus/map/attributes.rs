#[svr_proof::module]
pub mod functions {
    #[given(found: exists!(a: A, r(a)))]
    #[given(step: fn(x: A, hx: proof!(r(x))) -> proof!(s(x)))]
    #[prove(exists!(a: A, s(a)))]
    pub fn map<A>(r: fn(A) -> Prop, s: fn(A) -> Prop) {
        let (a, ha) = found;
        let hs = step(a, ha);
        (a, hs)
    }
}
