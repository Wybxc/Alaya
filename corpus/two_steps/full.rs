#[svr_proof::module]
pub mod functions {
    pub fn two_steps(n: Int) -> exists!(b: Int, n + 1 < b) {
        fn greater(start: Int) -> exists!(a: Int, start < a) {
            (start + 1, Int::lt_add_one(start))
        }

        let (a, ha) = greater(n);
        let (b, hb) = greater(a);
        let first = Int::next_le_of_lt(n, a, ha);
        let bound = Int::lt_of_le_of_lt(n + 1, a, b, first, hb);
        (b, bound)
    }
}
