//! Free functions verified from rustc MIR without a case-specific interpreter.
#![forbid(unsafe_code)]

#[alaya::ensures(result >= a)]
#[alaya::ensures(result >= b)]
#[alaya::ensures(result == a || result == b)]
pub fn maximum(a: i32, b: i32) -> i32 {
    if a >= b { a } else { b }
}

#[alaya::ensures(result >= a && result >= b && result >= c)]
#[alaya::ensures(result == a || result == b || result == c)]
pub fn three(a: i32, b: i32, c: i32) -> i32 {
    let ab = maximum(a, b);
    maximum(ab, c)
}

#[alaya::requires(n < u8::MAX)]
#[alaya::ensures(result == n + 1)]
pub fn step(n: u8) -> u8 {
    n + 1
}

#[alaya::ensures(result.0 <= result.1)]
#[alaya::ensures(result == (a, b) || result == (b, a))]
pub fn sorted(a: i16, b: i16) -> (i16, i16) {
    if a <= b { (a, b) } else { (b, a) }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Side {
    Left,
    Right,
}

#[alaya::ensures(side == Side::Left ==> result == pair.0)]
#[alaya::ensures(side == Side::Right ==> result == pair.1)]
pub fn choose(pair: (i16, i16), side: Side) -> i16 {
    match side {
        Side::Left => pair.0,
        Side::Right => pair.1,
    }
}

#[alaya::ensures(result == (a && !b))]
pub fn one_sided(a: bool, b: bool) -> bool {
    a && !b
}
