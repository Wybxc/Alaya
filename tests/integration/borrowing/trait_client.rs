//! Exercise the actual Rust method dispatch as well as its verified interpretation.
use contracts::selectors::{Combine, First, Larger, Select};

fn replace<S: Select>(pair: &mut (i32, i32), next: i32) -> i32 {
    std::mem::replace(S::select(pair), next)
}

#[test]
fn dispatch_preserves_the_returned_place_and_value() {
    let mut pair = (i32::MIN, i32::MAX);
    assert_eq!(replace::<First>(&mut pair, 1), i32::MIN);
    let bound = Larger::combine(pair.0, pair.1);
    assert_eq!(replace::<Larger>(&mut pair, -1), bound);
    assert_eq!(pair, (1, -1));
}
