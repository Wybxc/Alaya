#[svr_proof::module]
pub mod functions {
    pub fn trans<A>(a: A, b: A, c: A, ab: proof!(a == b), bc: proof!(b == c)) -> proof!(a == c) {
        transport(Eq::congr(Eq::refl(Eq::<A>(a)), Eq::symm(bc)), ab)
    }
}
