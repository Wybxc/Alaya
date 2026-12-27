//! The example binary uses the library's contracts across a crate boundary.
use alaya::spec;
use pure::{maximum as higher, three};

#[spec]
#[ensures(result >= samples.0 && result >= samples.1)]
#[ensures(result >= samples.2 && result >= floor)]
pub fn peak(samples: (i32, i32, i32), floor: i32) -> i32 {
    let observed = three(samples.0, samples.1, samples.2);
    higher(observed, floor)
}

fn main() {
    assert_eq!(peak((-5, 4, 2), 1), 4);
}
