//! Checked without function-level opt-in. The two proofs see different stores.
use alaya::proof;

pub fn one() -> u8 {
    1
}
pub fn two() -> u8 {
    one() + 1
}

pub fn step(x: u8) -> u8 {
    if x < 255 {
        proof! { auto() }
        x + 1
    } else {
        x
    }
}

pub fn cut(x: u8) -> u8 {
    let y = x;
    if y < 255 {
        proof! {
            let h: proof!(y < 255) = auto();
            assert!(y + 1 <= 255, Int::next_le_of_lt(y, 255, h));
            auto()
        }
        y + 1
    } else {
        y
    }
}

pub fn bump(x: &mut u8) {
    let y = &mut *x;
    if *y < 255 {
        proof! { auto() }
        *y += 1;
    }
}

#[alaya::requires(*x < u8::MAX)]
#[alaya::ensures(*x == old(*x) + 1)]
pub fn inc(x: &mut u8) {
    *x += 1;
}

fn main() {}
