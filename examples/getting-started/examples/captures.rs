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
