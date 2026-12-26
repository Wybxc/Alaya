#[svr_proof::module]
pub mod functions {
    pub fn unpack<A>(r: fn(A) -> Prop, found: exists!(a: A, r(a))) -> exists!(a: A, r(a)) {
        Exists::elim(
            found,
            forall(|x: A| imply(r(x), |hx| Exists::intro(Exists(|y: A| r(y)), x, hx))),
            Exists(|a: A| r(a)),
        )
    }
}
