#[svr_proof::module]
pub mod consumer_laws {
    #[theorem]
    #[ensures(cap(a, b, result) && cap(b, c, result))]
    pub fn three(a: Int, b: Int, c: Int) -> Int {
        let mid = limits::maximum(a, b);
        let top = limits::maximum(mid, c);
        limits::through(a, b, mid, top);
        Int::le_trans(b, mid, top);
        #[by(enclose)]
        have!(last_pair, cap(b, c, top));
        return top;
    }

    #[theorem]
    #[requires(x <= y)]
    #[ensures(cap(x, y, y))]
    #[by(enclose)]
    pub fn upper_pair(x: Int, y: Int) {}
}
