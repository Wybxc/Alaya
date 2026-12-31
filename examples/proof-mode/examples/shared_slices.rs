//! A shared descriptor can be copied. The two cell assertions must
//! still describe disjoint storage, even when both slices are the same.
#[alaya::module]
pub mod pair {
    #[logic]
    pub fn cells_at(
        left: fn(Int, Int) -> IProp,
        right: fn(Int, Int) -> IProp,
        i: Int,
        j: Int,
        x: Int,
        y: Int,
    ) -> IProp {
        sep(left(i, x), right(j, y))
    }

    #[logic]
    pub fn observed(
        left: fn(Int, Int) -> IProp,
        right: fn(Int, Int) -> IProp,
        i: Int,
        j: Int,
        x: Int,
        y: Int,
        a: Int,
        b: Int,
    ) -> IProp {
        sep(empty(a == x && b == y), cells_at(left, right, i, j, x, y))
    }
}

#[alaya::total]
#[alaya::spatial(x, y)]
#[requires(i < left.len() && j < right.len())]
#[requires(pair::cells_at(cells(left), cells(right), i, j, x, y))]
#[ensures(pair::observed(cells(left), cells(right), i, j, x, y, result.0, result.1))]
pub fn read_pair(left: &[u16], right: &[u16], i: usize, j: usize) -> (u16, u16) {
    (left[i], right[j])
}

#[alaya::spatial(x, y)]
#[requires(i < s.len() && j < s.len())]
#[requires(pair::cells_at(cells(s), cells(s), i, j, x, y))]
#[ensures(pair::observed(cells(s), cells(s), i, j, x, y, result.0, result.1))]
pub fn read(s: &[u16], i: usize, j: usize) -> (u16, u16) {
    let copy = s;
    read_pair(s, copy, i, j)
}

#[alaya::total]
#[alaya::spatial(x, y)]
#[requires(i < s.len() && j < s.len())]
#[requires(pair::cells_at(cells(s), cells(s), i, j, x, y))]
#[ensures(pair::cells_at(cells(s), cells(s), i, j, y, x))]
pub fn exchange(s: &mut [u16], i: usize, j: usize) {
    let (a, b) = read_pair(s, s, i, j);
    s[i] = b;
    s[j] = a;
}

fn main() {}
