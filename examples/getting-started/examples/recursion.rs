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

fn main() {}
