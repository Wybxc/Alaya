//! The returned reference picks a field of the array, even when several
//! fields contain the same number. Its caller keeps every other field.

#[alaya::total]
#[alaya::requires(i < xs.len())]
#[alaya::ensures(refers_to(result, xs[i]))]
#[alaya::ensures(*xs == old(*xs))]
pub fn at(xs: &mut [u16; 2], i: usize) -> &mut u16 {
    &mut xs[i]
}

#[alaya::total]
#[alaya::requires(i < xs.len())]
#[alaya::ensures(result == old(xs[i]))]
#[alaya::ensures(xs[i] == value)]
#[alaya::ensures(i == 0 || xs[0] == old(xs[0]))]
#[alaya::ensures(i == 1 || xs[1] == old(xs[1]))]
pub fn replace(xs: &mut [u16; 2], i: usize, value: u16) -> u16 {
    let p = at(xs, i);
    let previous = *p;
    *p = value;
    previous
}

#[alaya::ensures(i >= xs.len() || result == xs[i])]
#[alaya::ensures(i < xs.len() || result == 0)]
pub fn read_or_zero(xs: &[u16; 2], i: usize) -> u16 {
    if i < xs.len() {
        xs[i]
    } else {
        0
    }
}

#[alaya::ensures(result[0] == b && result[1] == a)]
pub fn flipped(a: u16, b: u16) -> [u16; 2] {
    let mut values = [a; 2];
    values[0] = b;
    alaya::proof! {
        let written: proof!(values[0] == b) = auto();
        auto()
    }
    values
}

fn main() {}
