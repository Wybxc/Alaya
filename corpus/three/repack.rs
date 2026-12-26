#[svr_proof::module]
pub mod consumer_laws {
    pub fn three(a: Int, b: Int, c: Int) -> exists!(top: Int, cap(a, b, top) && cap(b, c, top)) {
        let (mid, (a_mid, b_mid)) = limits::maximum(a, b);
        let (top, (mid_top, c_top)) = limits::maximum(mid, c);

        let ab = limits::through(a_mid, b_mid, mid_top);
        let b_top = Int::le_trans(b_mid, mid_top);
        let bc = limits::through(b_top, c_top, Int::le_refl(top));
        fn repack() -> exists!(z: Int, cap(a, b, z) && cap(b, c, z)) {
            (top, (ab, bc))
        }
        let (z, both) = repack();
        (z, both)
    }

    pub fn upper_pair(x: Int, y: Int, xy: proof!(x <= y)) -> proof!(cap(x, y, y)) {
        let yy = Int::le_refl(y);
        limits::through(xy, yy, yy)
    }
}
