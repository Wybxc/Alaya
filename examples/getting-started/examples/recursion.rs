//! A decreasing count pays for every additional activation. The
//! mathematical postcondition still describes the original caller.
#[alaya::total]
#[alaya::requires(*out + n <= u8::MAX)]
#[alaya::ensures(*out == old(*out) + n)]
pub fn add_units(out: &mut u8, n: u8) {
    if n != 0 {
        *out += 1;
        add_units(out, n - 1);
    }
}

/// Alternating which side takes the next unit computes both halves.
/// The bounds are mathematical, so the upper bound can reach 256.
#[alaya::ensures(2 * result <= n && n <= 2 * result + 1)]
pub fn lower(n: u8) -> u8 {
    if n == 0 { 0 } else { upper(n - 1) }
}

#[alaya::ensures(n <= 2 * result && 2 * result <= n + 1)]
pub fn upper(n: u8) -> u8 {
    if n == 0 { 0 } else { lower(n - 1) + 1 }
}

#[alaya::total]
#[alaya::ensures(result == 128)]
pub fn split_maximum() -> u8 {
    upper(u8::MAX)
}

/// A small distance is enough, even when both endpoints are near u64::MAX.
#[alaya::requires(start <= limit && limit - start <= 1000)]
#[alaya::ensures(result == limit)]
pub fn advance(start: u64, limit: u64) -> u64 {
    if start < limit {
        advance(start + 1, limit)
    } else {
        start
    }
}

/// Opening a pair resets the inner counter. The number of unopened
/// pairs decreases on that edge, so the two counters decrease in order.
#[alaya::requires(2 * pairs + pending <= u8::MAX)]
#[alaya::ensures(result == 2 * pairs + pending)]
pub fn units(pairs: u8, pending: u8) -> u8 {
    if pending != 0 {
        units(pairs, pending - 1) + 1
    } else if pairs != 0 {
        units(pairs - 1, 2)
    } else {
        0
    }
}

/// Fuse two tokens of one color into one of the other color. Either
/// count can grow. Each fusion reduces the total number of tokens by one.
#[alaya::decreases(red + blue)]
#[alaya::requires(red + blue <= u8::MAX)]
#[alaya::ensures(result <= red + blue && red + blue <= result + 2)]
pub fn fusions(red: u8, blue: u8) -> u8 {
    if red >= 2 {
        1 + fusions(red - 2, blue + 1)
    } else if blue >= 2 {
        1 + fusions(red + 1, blue - 2)
    } else {
        0
    }
}

fn main() {}
