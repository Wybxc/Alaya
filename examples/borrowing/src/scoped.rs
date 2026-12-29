use crate::larger_mut;

/// Increment a maximal field twice, stopping at the limit.
/// Return its value after the first opportunity to increment.
#[alaya::ensures(
    (old(p.0) >= old(p.1) && p.1 == old(p.1)
        && ((old(p.0) < limit && result == old(p.0) + 1) ||
            (old(p.0) >= limit && result == old(p.0)))
        && ((result < limit && p.0 == result + 1) ||
            (result >= limit && p.0 == result))) ||
    (old(p.1) >= old(p.0) && p.0 == old(p.0)
        && ((old(p.1) < limit && result == old(p.1) + 1) ||
            (old(p.1) >= limit && result == old(p.1)))
        && ((result < limit && p.1 == result + 1) ||
            (result >= limit && p.1 == result)))
)]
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
