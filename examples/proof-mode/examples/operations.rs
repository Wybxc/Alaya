//! An open client and two providers with different behavior.
#[alaya::requires(own(*cell))]
#[alaya::ensures(points_to(*cell,old(*cell) + result))]
#[alaya::ensures(result <= 2)]
pub fn twice(
    cell: &mut u8,
    #[total]
    #[requires(own(*x))]
    #[ensures(points_to(*x,old(*x) + result))]
    #[ensures(result <= 1)]
    attempt: fn(x: &mut u8) -> u8,
) -> u8 {
    let first = attempt(cell);
    let second = attempt(cell);
    first + second
}

#[alaya::ensures(*x == old(*x) + result)]
#[alaya::ensures(result <= 1)]
pub fn tick(x: &mut u8) -> u8 {
    if *x < u8::MAX {
        *x += 1;
        1
    } else {
        0
    }
}

#[alaya::ensures(*x == old(*x) && result == 0)]
pub fn skip(x: &mut u8) -> u8 {
    let _ = x;
    0
}

#[alaya::ensures(points_to(pair.0, old(pair.0) + result))]
#[alaya::ensures(pair.1 == old(pair.1) && result <= 2)]
pub fn try_twice(pair: &mut (u8, u8)) -> u8 {
    twice(&mut pair.0, tick)
}

#[alaya::ensures(*cell == old(*cell) + result && result <= 2)]
pub fn refuse(cell: &mut u8) -> u8 {
    twice(cell, skip)
}

fn main() {}
