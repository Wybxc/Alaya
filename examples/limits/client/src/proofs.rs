#[alaya::module]
pub mod consumer_laws {
    pub fn three(a: Int, b: Int, c: Int) -> exists!(top: Int, cap(a, b, top) && cap(b, c, top)) {
        let (mid, mid_bounds) = limits::maximum(a, b);
        let (top, top_bounds) = limits::maximum(mid, c);
        let first_pair = limits::through(a, b, mid, top, auto(), auto(), auto());
        let b_top = Int::le_trans(b, mid, top, auto(), auto());
        let last_pair: proof!(cap(b, c, top)) = unfold(cap, (b_top, auto()));
        (top, (first_pair, last_pair))
    }

    pub fn upper_pair(x: Int, y: Int, xy: proof!(x <= y)) -> proof!(cap(x, y, y)) {
        unfold(cap, (xy, Int::le_refl(y)))
    }
}
