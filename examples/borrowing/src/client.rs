use crate::larger_mut;

/// Requires the maximum to be smaller than i32::MAX.
#[alaya::requires(p.0 < i32::MAX && p.1 < i32::MAX)]
pub fn increase_max(p: &mut (i32, i32)) {
    *larger_mut(p) += 1;
}
