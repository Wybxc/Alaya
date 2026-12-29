#[alaya::module(definitions(cap))]
pub mod limits {
    pub fn maximum(a: Int, b: Int) -> exists!(z: Int, (z == a || z == b) && (a <= z && b <= z)) {
        match Int::le_cases(a, b) {
            Ordered(ab) => (b, auto()),
            Reversed(ba) => {
                let bound = Int::le_of_lt(ba);
                (a, auto())
            }
        }
    }

    #[by(enclose)]
    pub fn through(
        a: Int,
        b: Int,
        mid: Int,
        top: Int,
        am: proof!(a <= mid),
        bm: proof!(b <= mid),
        mt: proof!(mid <= top),
    ) -> proof!(cap(a, b, top)) {
        let left = Int::le_trans(am, mt);
        let right = Int::le_trans(bm, mt);
        auto()
    }
}
