#[svr_proof::module]
pub mod order {
    pub fn le_chain(
        a: Int,
        b: Int,
        c: Int,
        d: Int,
        ab: Proof<{ a <= b }>,
        bc: Proof<{ b <= c }>,
        cd: Proof<{ c <= d }>,
    ) -> Proof<{ a <= d }> {
        calc! {
            a <= b => ab;
            b <= c => auto();
            c <= d => cd;
        }
    }
}
