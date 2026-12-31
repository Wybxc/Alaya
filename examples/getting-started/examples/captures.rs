//! Each call borrows or consumes the environment selected by rustc.
#[alaya::total]
#[alaya::ensures(result.0 == seed && result.1 == input)]
pub fn shift(seed: u32, input: u32) -> (u32, u32) {
    let mut state = seed;
    let mut step = move |x: u32| {
        let old = state;
        state = x;
        old
    };
    (step(input), step(3))
}

/// Zero is a stop marker. On that input the closure keeps its loan
/// forever. Whenever both calls return, they report the two old states.
#[allow(clippy::empty_loop)]
#[alaya::ensures(result.0 == seed && result.1 == first)]
pub fn until_stop(seed: u16, first: u16, second: u16) -> (u16, u16) {
    let mut state = seed;
    let mut take = move |next: u16| {
        if next == 0 {
            loop {}
        }
        let old = state;
        state = next;
        old
    };
    (take(first), take(second))
}

#[alaya::ensures(result == (input < limit))]
pub fn below(limit: u32, input: u32) -> bool {
    let test = move |x: u32| x < limit;
    test(input)
}

pub fn consume(input: u32) -> u32 {
    let cell = Box::new(input);
    let take = move || {
        let owned = cell;
        *owned
    };
    take()
}

fn main() {}
