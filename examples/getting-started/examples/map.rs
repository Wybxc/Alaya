//! One open proof for two calls. The closure body is checked at each binding.
#[alaya::ensures(result.0 == old(f.0) && result.1 == xs.0 && f.0 == xs.1)]
pub fn map_pair<F: FnMut(u32) -> u32>(
    xs: (u32, u32),
    #[operation(fn(state: &mut (u32,), value: u32) -> u32)]
    #[total]
    #[ensures(result == old(state.0) && state.0 == value)]
    f: &mut F,
) -> (u32, u32) {
    (f(xs.0), f(xs.1))
}

#[alaya::total]
#[alaya::ensures(result.0 == seed && result.1 == input)]
pub fn shift(seed: u32, input: u32) -> (u32, u32) {
    let mut state = seed;
    let mut step = move |x: u32| {
        let old = state;
        state = x;
        old
    };
    map_pair((input, 3), &mut step)
}

#[alaya::total]
#[alaya::ensures(result == (seed, a, b) && *held == old(*held))]
pub fn rotate(seed: u32, a: u32, b: u32, held: &mut u32) -> (u32, u32, u32) {
    let _ = held;
    let mut state = seed;
    let mut step = move |next: u32| {
        let prior = state;
        if next != state {
            state = next;
        }
        prior
    };
    let (first, second) = map_pair((a, b), &mut step);
    (first, second, step(0))
}

fn main() {}
