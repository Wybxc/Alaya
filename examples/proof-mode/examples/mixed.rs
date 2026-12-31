// The predicate owns one slice cell. The ordinary field view accounts for
// the counter. Bounds and overflow checks use the same input observations.
#[alaya::module]
pub mod contents {
    #[logic]
    pub fn slot(at: fn(Int, Int) -> IProp, i: Int, x: Int) -> IProp {
        at(i, x)
    }
    pub fn flip(p: IProp, q: IProp) -> proof!(entails(sep(p, q), sep(q, p))) {
        |(left, right)| (right, left)
    }
    #[logic]
    pub fn exchange(at: fn(Int, Int) -> IProp, i: Int, y: Int, x: Int, z: Int) -> IProp {
        sep(empty(x == z), at(i, y))
    }
}

/// A field-only contract. No knowledge of the slice or the caller's
/// predicate is available when checking this helper.
#[alaya::requires(*cur < u16::MAX)]
#[alaya::ensures(*cur == old(*cur) + 1)]
pub fn advance(cur: &mut u16) {
    *cur += 1;
}

#[alaya::total]
#[alaya::spatial(previous)]
#[requires(contents::slot(cells(data), i, previous))]
#[requires(i < data.len())]
#[requires(*count < u16::MAX)]
#[requires(own(*count))]
#[ensures(contents::exchange(cells(data), i, value, previous, result))]
#[ensures(points_to(*count,old(*count)+1))]
pub fn replace(data: &mut [u16], i: usize, count: &mut u16, value: u16) -> u16 {
    let old = data[i];
    data[i] = value;
    #[allow(unused_variables)]
    let before = *count;
    advance(count);
    alaya::proof! {
        assert!(points_to(*count, before + 1), auto());
        checkpoint!(contents::slot(cells(data), i, value));
        assert!(
            sep(own(i), points_to(*count, before + 1)),
            contents::flip(points_to(*count, before + 1), own(i)),
        );
        assert!(*count > before, auto());
    }
    old
}

/// Use only the callback's public contract. Its first return value
/// and the updated counter must survive the second invocation.
#[alaya::total]
#[alaya::spatial(previous)]
#[requires(contents::slot(cells(data), i, previous))]
#[requires(i < data.len())]
#[requires(*count <= u16::MAX - 2)]
#[requires(own(*count))]
#[ensures(contents::exchange(cells(data), i, value, previous, result))]
#[ensures(points_to(*count,old(*count)+2))]
pub fn twice_by(
    data: &mut [u16],
    i: usize,
    count: &mut u16,
    value: u16,
    #[total]
    #[spatial(previous)]
    #[requires(contents::slot(cells(data), i, previous))]
    #[requires(i < data.len())]
    #[requires(*count < u16::MAX)]
    #[requires(own(*count))]
    #[ensures(contents::exchange(cells(data), i, value, previous, result))]
    #[ensures(points_to(*count,old(*count)+1))]
    put: fn(data: &mut [u16], i: usize, count: &mut u16, value: u16) -> u16,
) -> u16 {
    let prior = put(data, i, count, 0);
    put(data, i, count, value);
    prior
}

#[alaya::total]
#[alaya::spatial(previous)]
#[requires(contents::slot(cells(data), i, previous))]
#[requires(i < data.len())]
#[requires(*count <= u16::MAX - 2)]
#[requires(own(*count))]
#[ensures(contents::exchange(cells(data), i, value, previous, result))]
#[ensures(points_to(*count,old(*count)+2))]
pub fn twice(data: &mut [u16], i: usize, count: &mut u16, value: u16) -> u16 {
    twice_by(data, i, count, value, replace)
}

fn main() {}
