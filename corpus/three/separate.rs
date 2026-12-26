#[svr_proof::module]
pub mod consumer_laws {
    pub fn three(a: Int, b: Int, c: Int) -> exists!(top: Int, cap(a, b, top) && cap(b, c, top)) {
        let (mid, lower) = limits::maximum(a, b);
        let (top, upper) = limits::maximum(mid, c);
        let (a_mid, b_mid) = lower;
        let (mid_top, c_top) = upper;

        let ab = limits::through(a_mid, b_mid, mid_top);
        let b_top = Int::le_trans(b_mid, mid_top);
        let bc = limits::through(b_top, c_top, Int::le_refl(top));
        (top, (ab, bc))
    }

    pub fn upper_pair(x: Int, y: Int, xy: proof!(x <= y)) -> proof!(cap(x, y, y)) {
        let yy = Int::le_refl(y);
        limits::through(xy, yy, yy)
    }
}
