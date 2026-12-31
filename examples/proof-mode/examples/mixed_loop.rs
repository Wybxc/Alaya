//! Each iteration publishes the same progress in a slice and a
//! separately borrowed counter. The loop header relates them to done.
#[alaya::module]
pub mod contents {
    #[logic]
    pub fn progress(at: fn(Int, Int) -> IProp, n: Int) -> IProp {
        at(0, n)
    }
}

#[alaya::total]
#[alaya::spatial]
#[requires(!data.is_empty())]
#[requires(contents::progress(cells(data), 0))]
#[requires(points_to(*count, 0))]
#[ensures(points_to(*count, limit))]
#[ensures(contents::progress(cells(data), limit))]
pub fn fill(data: &mut [u16], count: &mut u16, limit: u16) {
    let mut done = 0u16;
    #[invariant(done <= limit)]
    #[invariant(contents::progress(cells(data), done))]
    #[invariant(points_to(*count, done))]
    #[decreases(limit - done)]
    while done < limit {
        *count += 1;
        done += 1;
        data[0] = done;
    }
}

fn main() {}
