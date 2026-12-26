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
        let ac: Proof<{ a <= c }> = Int::le_trans(ab, bc);
        Int::le_trans(ac, cd)
    }
}
