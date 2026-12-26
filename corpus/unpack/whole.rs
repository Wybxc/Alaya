#[svr_proof::module]
pub mod functions {
    pub fn unpack<A>(r: fn(A) -> Prop, found: exists!(a: A, r(a))) -> exists!(a: A, r(a)) {
        found
    }
}
