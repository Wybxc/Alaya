//! The example binary uses the library's contracts across a crate boundary.
use pure::{maximum as higher, three};

#[alaya::ensures(result >= samples.0 && result >= samples.1)]
#[alaya::ensures(result >= samples.2 && result >= floor)]
#[alaya::ensures(result == samples.0 || result == samples.1 || result == samples.2 || result == floor)]
pub fn peak(samples: (i32, i32, i32), floor: i32) -> i32 {
    let observed = three(samples.0, samples.1, samples.2);
    higher(observed, floor)
}

fn main() {
    assert!(peak((-5, 4, 2), 1) == 4);
}
