//! One open proof for two calls. The closure body is checked at each binding.
#[alaya::ensures(result.0 == old(f.0) && result.1.model() == xs.0.model() && f.0.model() == xs.1.model())]
pub fn map_pair<T, U, F: FnMut(T) -> U>(
    xs: (T, T),
    #[operation(fn(state: &mut (u32,), value: u16) -> u32)]
    #[total]
    #[ensures(result == old(state.0) && state.0.model() == value.model())]
    f: &mut F,
) -> (U, U) {
    (f(xs.0), f(xs.1))
}

#[alaya::total]
#[alaya::ensures(result.0 == seed && result.1.model() == input.model())]
pub fn shift(seed: u32, input: u16) -> (u32, u32) {
    let mut state = seed;
    let mut step = move |x: u16| {
        let old = state;
        state = x as u32;
        old
    };
    map_pair((input, 3), &mut step)
}

#[alaya::total]
#[alaya::ensures(result.0 == seed && result.1.model() == a.model() &&
    result.2.model() == b.model() && *held == old(*held))]
pub fn rotate(seed: u32, a: u16, b: u16, held: &mut u32) -> (u32, u32, u32) {
    let _ = held;
    let mut state = seed;
    let mut step = move |next: u16| {
        let next = next as u32;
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
