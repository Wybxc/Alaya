use crate::larger_mut;

/// Increment a maximal field twice, stopping at the limit.
/// Return its value after the first opportunity to increment.
pub fn bump_twice(p: &mut (i32, i32), limit: i32) -> i32 {
    let primary = larger_mut(p);
    let intermediate = {
        let nested = &mut *primary;
        if *nested < limit {
            *nested += 1;
        }
        *nested
    };
    if *primary < limit {
        *primary += 1;
    }
    intermediate
}
