//! The loop transfers one unit at a time between distinct cells.
use alaya::proof;

#[alaya::requires(sep(points_to(pair.0, 0), points_to(pair.1, n)))]
#[alaya::ensures(sep(points_to(pair.0, n), points_to(pair.1, 0)))]
#[allow(unused_variables)] // `n` is used only in ghost expressions.
pub fn transfer(pair: &mut (u8, u8), n: u8) {
    #[alaya::invariant(sep(own(pair.0), points_to(pair.1, n - pair.0)))]
    #[alaya::decreases(pair.1)]
    while pair.1 > 0 {
        proof! {
            assert!(sep(points_to(pair.0, n - pair.1), own(pair.1)), auto());
        }
        pair.0 += 1;
        pair.1 -= 1;
    }
}

fn main() {}
