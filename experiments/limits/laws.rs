#[svr_proof::module]
pub mod limits {
    #[theorem]
    #[ensures((result == a || result == b) && (a <= result && b <= result))]
    pub fn maximum(a: Int, b: Int) -> Int {
        match Int::le_cases(a, b) {
            Ordered => return b,
            Reversed => {
                Int::le_of_lt(b, a);
                return a;
            }
        }
    }

    #[theorem]
    #[requires(a <= mid)]
    #[requires(b <= mid)]
    #[requires(mid <= top)]
    #[ensures(cap(a, b, top))]
    #[by(enclose)]
    pub fn through(a: Int, b: Int, mid: Int, top: Int) {
        #[by(auto)]
        Int::le_trans(a, mid, top);
        #[by(auto)]
        Int::le_trans(b, mid, top);
    }
}
