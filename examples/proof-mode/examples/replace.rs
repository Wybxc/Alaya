//! A contract with no user-supplied theorem. The caller supplies the
//! chosen cell, and can keep any disjoint part of the slice as a frame.
#[alaya::module]
pub mod contents {
    #[logic]
    pub fn entry(at: fn(Int, Int) -> IProp, n: Int, i: Int, v: Int) -> IProp {
        sep(empty(0 <= i && i < n), at(i, v))
    }

    #[logic]
    pub fn slot(at: fn(Int, Int) -> IProp, i: Int, v: Int) -> IProp {
        at(i, v)
    }

    #[logic]
    pub fn out(at: fn(Int, Int) -> IProp, i: Int, new: Int, old: Int, r: Int) -> IProp {
        sep(empty(r == old), at(i, new))
    }
}

#[alaya::spatial(v)]
#[requires(contents::entry(cells(buf), buf.len(), at, v))]
#[ensures(contents::out(cells(buf), at, new, v, result))]
pub fn replace(buf: &mut [u16], at: usize, new: u16) -> u16 {
    let old = buf[at];
    buf[at] = new;
    alaya::proof! { checkpoint!(contents::slot(cells(buf), at, new)); }
    old
}

fn main() {}
