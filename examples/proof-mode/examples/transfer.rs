//! The loop transfers one unit at a time between distinct cells.
use alaya::proof;
use proof_mode::resources as laws;

#[alaya::requires(sep(points_to(pair.0, 0), points_to(pair.1, n)))]
#[alaya::ensures(sep(points_to(pair.0, n), points_to(pair.1, 0)))]
#[allow(unused_variables)] // `n` is used only in ghost expressions.
pub fn transfer(pair: &mut (u8, u8), n: u8) {
    #[alaya::invariant(some_of(|done| sep(
        points_to(pair.0, done),
        points_to(pair.1, n - done)
    )))]
    #[alaya::decreases(pair.1)]
    while pair.1 > 0 {
        proof! {
            assert!(
                sep(points_to(pair.0, n - pair.1), own(pair.1)),
                laws::exchange(own(pair.1), points_to(pair.0, n - pair.1)),
            );
        }
        pair.0 += 1;
        pair.1 -= 1;
    }
}

/// A separately verified caller can use the published spatial contract.
#[alaya::requires(sep(points_to(pair.0, 0), own(pair.1)))]
#[alaya::ensures(sep(points_to(pair.0, old(pair.1)), points_to(pair.1, 0)))]
pub fn sweep(pair: &mut (u8, u8)) {
    let n = pair.1;
    proof! {
        assert!(sep(own(pair.1), own(pair.0)), laws::exchange(own(pair.0), own(pair.1)));
        let (first, second) = resources(pair.0, pair.1);
        let (left, right) = apply_spec(transfer, first, second);
        frame(left, right)
    }
    transfer(pair, n);
}

fn main() {}
