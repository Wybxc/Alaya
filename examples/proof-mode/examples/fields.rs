//! One call borrows a single field, the other borrows two in reverse order.
use alaya::proof;

#[alaya::requires(*x < u8::MAX)]
#[alaya::ensures(*x == old(*x) + 1)]
pub fn inc(x: &mut u8) {
    *x += 1;
}

#[alaya::requires(pair.0 < u8::MAX)]
#[alaya::ensures(pair.0 == old(pair.0) + 1 && pair.1 == old(pair.1) && result == pair.1)]
pub fn bump_left(pair: &mut (u8, u8)) -> u8 {
    proof! {
        let bound: proof!(pair.0 < 255) = auto();
        let (other, cell) = resources(pair.1, pair.0);
        let updated = apply_spec(inc, cell);
        frame(updated, other)
    }
    inc(&mut pair.0);
    pair.1
}

#[alaya::ensures(*x == old(*y) && *y == old(*x))]
#[allow(clippy::manual_swap)] // Exercise the three verified field operations.
pub fn swap(x: &mut u8, y: &mut u8) {
    let saved = *x;
    *x = *y;
    *y = saved;
}

#[alaya::ensures(t.0 == old(t.2) && t.1 == old(t.1) && t.2 == old(t.0))]
pub fn ends(t: &mut (u8, u8, u8)) {
    use crate::swap as exchange;
    proof! {
        let (a, b, c) = resources(t.0, t.1, t.2);
        let (last, first) = apply_spec(exchange, c, a);
        frame(first, b, last)
    }
    exchange(&mut t.2, &mut t.0);
}

fn main() {}
