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

fn main() {}
