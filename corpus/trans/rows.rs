#[svr_proof::module]
pub mod functions {
    pub fn trans<A>(a: A, b: A, c: A, ab: proof!(a == b), bc: proof!(b == c)) -> proof!(a == c) {
        calc! {
            a == b => ab;
            _ == c => bc;
        }
    }
}
