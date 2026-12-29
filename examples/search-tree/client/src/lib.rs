#[alaya::module]
pub mod client {
    pub fn insert_twice(
        t: Bst,
        lo: Int,
        hi: Int,
        x: Int,
        y: Int,
        sorted: proof!(t.ordered(lo, hi)),
        lx: proof!(lo <= x),
        xh: proof!(x <= hi),
        ly: proof!(lo <= y),
        yh: proof!(y <= hi),
    ) -> proof!(t.insert(x).insert(y).ordered(lo, hi)) {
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

/// An entire interval fits after rescaling. The library's monotonicity
/// proof supplies the missing bounds for an individual interior key.
#[alaya::requires(search_tree::within(lo, x, hi) && 0 <= k)]
#[alaya::requires(i32::MIN <= lo * k && hi * k <= i32::MAX)]
#[alaya::ensures(result == (lo * k, x * k, hi * k))]
#[alaya::ensures(search_tree::within(result.0, result.1, result.2))]
#[alaya::using(search_tree::keys::scale_bounds(lo, x, hi, k))]
pub fn scale_key(lo: i32, x: i32, hi: i32, k: i32) -> (i32, i32, i32) {
    (lo * k, x * k, hi * k)
}
