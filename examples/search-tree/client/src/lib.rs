#[alaya::module]
pub mod client {
    pub fn insert_twice(
        t: Bst,
        lo: Int,
        hi: Int,
        x: Int,
        y: Int,
        sorted: proof!(ordered(t, lo, hi)),
        lx: proof!(lo <= x),
        xh: proof!(x <= hi),
        ly: proof!(lo <= y),
        yh: proof!(y <= hi),
    ) -> proof!(ordered(insert(y, insert(x, t)), lo, hi)) {
        let once = order::insert_ordered(sorted, lx, xh);
        order::insert_ordered(once, ly, yh)
    }

    pub fn bounds(
        lo: Int,
        x: Int,
        y: Int,
        hi: Int,
        lx: proof!(lo <= x),
        xy: proof!(x <= y),
        yh: proof!(y <= hi),
    ) -> proof!(within(lo, x, hi) && within(lo, y, hi)) {
        let first = order::range(lx, Int::le_trans(xy, yh));
        let second = order::range(Int::le_trans(lx, xy), yh);
        (first, second)
    }
}
