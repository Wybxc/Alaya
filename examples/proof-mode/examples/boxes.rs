//! A public allocation contract, a consuming operation and a client.
//! The returned address is chosen by the physical allocator.
#[alaya::module]
pub mod memory {
    #[logic]
    pub fn vacant() -> IProp {
        emp()
    }

    #[logic]
    pub fn equal(x: Int, y: Int) -> IProp {
        empty(x == y)
    }

    #[logic]
    pub fn owner(
        ticket: fn(Int, Int) -> IProp,
        at: fn(Int, Int) -> IProp,
        p: Int,
        x: Int,
    ) -> IProp {
        sep(ticket(p, 0), at(p, x))
    }
}

#[alaya::total]
#[alaya::spatial]
#[requires(memory::vacant())]
#[ensures(memory::owner(allocation(result), cells(*result), result, x))]
pub fn create(x: u32) -> Box<u32> {
    Box::new(x)
}

#[expect(
    clippy::boxed_local,
    reason = "exercise consuming a live heap allocation"
)]
#[alaya::spatial(previous)]
#[requires(memory::owner(allocation(b), cells(*b), b, previous))]
#[ensures(memory::equal(result, previous))]
pub fn consume(b: Box<u32>) -> u32 {
    *b
}

#[alaya::total]
#[alaya::spatial]
#[requires(memory::vacant())]
#[ensures(memory::equal(result, x))]
pub fn roundtrip(x: u32) -> u32 {
    let b = create(x);
    consume(b)
}

#[alaya::spatial]
#[requires(memory::vacant())]
#[ensures(memory::equal(result, y))]
pub fn replace(x: u32, y: u32) -> u32 {
    let first = Box::new(x);
    let mut second = Box::new(x);
    *second = y;
    drop(first);
    *second
}

// The first call returns a live owner. The second call must preserve
// it and still have enough fresh identities for its own allocation.
#[alaya::total]
#[alaya::ensures(result == y)]
pub fn successive(x: u32, y: u32) -> u32 {
    let first = create(x);
    let second = create(y);
    consume(first);
    consume(second)
}

// The ABI transfers both owners. No explicit resource predicates are
// needed for moving, taking a field and dropping the rest of a pair.
pub fn exchange(a: Box<u32>, b: Box<u32>) -> (Box<u32>, Box<u32>) {
    (b, a)
}

pub fn second(pair: (Box<u32>, Box<u32>)) -> Box<u32> {
    pair.1
}

#[alaya::total]
pub fn pick(x: u32, y: u32) -> u32 {
    let pair = exchange(Box::new(x), Box::new(y));
    let kept = second(pair);
    *kept
}

pub fn select(value: u32, keep: bool) -> Option<Box<u32>> {
    if keep { Some(Box::new(value)) } else { None }
}

#[alaya::total]
pub fn take_or_default(entry: Option<Box<u32>>, default: u32) -> u32 {
    if let Some(b) = entry { *b } else { default }
}

pub fn optional(value: u32, keep: bool) -> u32 {
    take_or_default(select(value, keep), 7)
}

fn main() {}
