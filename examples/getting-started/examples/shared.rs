//! Shared projections and copies retain a connection to their lender.
//! A caller can use the read-only guarantee even with a weak postcondition.

#[alaya::total]
#[alaya::ensures(result <= pair.0)]
pub fn inspect(pair: &(u16, u16)) -> u16 {
    pair.0
}

#[alaya::total]
#[alaya::ensures(result == old(pair.1))]
#[alaya::ensures(pair.0 == replacement && pair.1 == old(pair.1))]
pub fn replace_first(pair: &mut (u16, u16), replacement: u16) -> u16 {
    let reader = &*pair;
    let copy = reader;
    let _bound = inspect(reader);
    let second = &copy.1;
    let saved = *second;
    pair.0 = replacement;
    saved
}

#[alaya::ensures(result == (old(*value), old(*value)))]
#[alaya::ensures(*value == next)]
pub fn observe_twice(value: &mut u16, next: u16) -> (u16, u16) {
    let left = &*value;
    let right = &*value;
    let seen = (*left, *right);
    *value = next;
    seen
}

#[alaya::total]
#[alaya::ensures(*output == input.1)]
pub fn copy_second(output: &mut u16, input: &(u16, u16)) {
    let _bound = inspect(input);
    *output = input.1;
}

// Each length query borrows only for the duration of the call.
#[alaya::ensures(result == data.len())]
pub fn extent(data: &mut [u16]) -> usize {
    data.len()
}

fn main() {}
