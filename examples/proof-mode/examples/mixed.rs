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
    *count += 1;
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

fn main() {}
