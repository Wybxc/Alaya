//! A counter can wait forever for a target beyond its ceiling.
//! The result contract on its own only constrains normal returns.
#[alaya::ensures(result == target)]
pub fn wait_for(target: u8, ceiling: u8) -> u8 {
    let mut i = 0;
    #[invariant(i <= target)]
    while i < target {
        if i < ceiling {
            i += 1;
        }
    }
    i
}

/// The unrestricted counter can always advance.
#[alaya::total]
#[alaya::ensures(result == target)]
pub fn count(target: u8) -> u8 {
    let mut i = 0;
    #[invariant(i <= target)]
    while i < target {
        i += 1;
    }
    i
}

/// Inverted bounds leave by unwinding. The result exists only on success.
#[alaya::may_unwind]
#[alaya::total]
#[alaya::ensures((lo <= hi && unwound() == 0) || (lo > hi && unwound() == 1))]
#[alaya::ensures(unwound() == 1 || (result.0 == lo && result.1 == hi))]
pub fn bounds(lo: u16, hi: u16) -> (u16, u16) {
    assert!(lo <= hi);
    (lo, hi)
}

/// Both fields change together. The cleanup path keeps the previous bounds.
#[alaya::may_unwind]
#[alaya::ensures((lo <= hi && unwound() == 0 && window.0 == lo && window.1 == hi)
    || (lo > hi && unwound() == 1 && window.0 == old(window.0) && window.1 == old(window.1)))]
pub fn install(window: &mut (u16, u16), lo: u16, hi: u16) {
    *window = bounds(lo, hi);
}

fn main() {}
