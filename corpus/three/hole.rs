#[svr_proof::module]
pub mod consumer_laws {
    pub fn three(a: Int, b: Int, c: Int) -> exists!(top: Int, cap(a, b, top) && cap(b, c, top)) {
        let (mid, (a_mid, b_mid)) = limits::maximum(a, b);
        let (top, (mid_top, c_top)) = limits::maximum(mid, c);

        let ab: proof!(cap(a, b, top)) = limits::through(a_mid, b_mid, mid_top);
        let b_top = calc! {
            b <= mid => auto();
            _ <= top => mid_top;
        };
        let bc: proof!(cap(b, c, top)) = limits::through(b_top, c_top, Int::le_refl(top));
        (top, (ab, bc))
    }

    pub fn upper_pair(x: Int, y: Int, xy: proof!(x <= y)) -> proof!(cap(x, y, y)) {
        let yy = Int::le_refl(y);
        limits::through(xy, yy, yy)
    }
}
