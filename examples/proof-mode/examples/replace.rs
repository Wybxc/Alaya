//! An abstract operation acts on one cell. Each call retains the other
//! cell, even when the argument of the next call depends on its result.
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

    #[logic]
    pub fn bounded(at: fn(Int, Int) -> IProp, i: Int, new: Int, old: Int, r: Int) -> IProp {
        sep(empty(0 <= r), sep(empty(r == old), at(i, new)))
    }

    #[logic]
    pub fn pair(at: fn(Int, Int) -> IProp, n: Int, x: Int, y: Int, a: Int, b: Int) -> IProp {
        sep(
            empty(0 <= x && x < n),
            sep(empty(0 <= y && y < n), sep(at(x, a), at(y, b))),
        )
    }

    #[logic]
    pub fn swapped(at: fn(Int, Int) -> IProp, x: Int, y: Int, a: Int, b: Int, r: Int) -> IProp {
        sep(empty(r == a), sep(at(x, b), at(y, a)))
    }
}

#[alaya::spatial(a, b)]
#[requires(contents::pair(cells(buf), buf.len(), x, y, a, b))]
#[ensures(contents::swapped(cells(buf), x, y, a, b, result))]
pub fn exchange_by(
    buf: &mut [u16],
    x: usize,
    y: usize,
    #[spatial(old)]
    #[requires(contents::entry(cells(data), data.len(), i, old))]
    #[ensures(contents::out(cells(data), i, v, old, result))]
    put: fn(data: &mut [u16], i: usize, v: u16) -> u16,
) -> u16 {
    let first = put(buf, x, 0);
    let second = put(buf, y, first);
    put(buf, x, second);
    first
}

// The concrete implementation additionally guarantees a nonnegative result.
#[alaya::spatial(v)]
#[requires(contents::entry(cells(buf), buf.len(), at, v))]
#[ensures(contents::bounded(cells(buf), at, new, v, result))]
pub fn replace(buf: &mut [u16], at: usize, new: u16) -> u16 {
    let old = buf[at];
    buf[at] = new;
    alaya::proof! { checkpoint!(contents::slot(cells(buf), at, new)); }
    old
}

#[alaya::spatial(a, b)]
#[requires(contents::pair(cells(buf), buf.len(), x, y, a, b))]
#[ensures(contents::swapped(cells(buf), x, y, a, b, result))]
pub fn exchange(buf: &mut [u16], x: usize, y: usize) -> u16 {
    exchange_by(buf, x, y, replace)
}

fn main() {}
