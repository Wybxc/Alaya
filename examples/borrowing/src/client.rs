use crate::larger_mut;

/// Requires the maximum to be smaller than i32::MAX.
#[alaya::requires(p.0 < i32::MAX && p.1 < i32::MAX)]
#[alaya::ensures(
    (old(p.0) >= old(p.1) && p.0 == old(p.0) + 1 && p.1 == old(p.1)) ||
    (old(p.1) >= old(p.0) && p.1 == old(p.1) + 1 && p.0 == old(p.0))
)]
pub fn increase_max(p: &mut (i32, i32)) {
    *larger_mut(p) += 1;
}
