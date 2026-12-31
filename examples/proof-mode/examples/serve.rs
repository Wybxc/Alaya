//! Each iteration marks the single owned cell busy, then returns it to
//! the ready state. The loop can keep the loan for its whole execution.
#[alaya::module]
pub mod service {
    #[logic]
    pub fn ready(at: fn(Int, Int) -> IProp, len: Int) -> IProp {
        sep(empty(0 < len), at(0, 0))
    }
}

#[alaya::spatial]
#[requires(service::ready(cells(data), data.len()))]
#[ensures(service::ready(cells(data), data.len()))]
pub fn serve(data: &mut [u16]) -> ! {
    #[invariant(service::ready(cells(data), data.len()))]
    loop {
        data[0] = 1;
        data[0] = 0;
    }
}

/// A request to run the service cannot reach the normal exit.
/// The other branch still has to return its cell intact.
#[alaya::spatial]
#[requires(service::ready(cells(data), data.len()))]
#[ensures(service::ready(cells(data), data.len()))]
#[ensures(mode == 0 && result == 0)]
pub fn read_or_serve(data: &mut [u16], mode: u8) -> u16 {
    if mode != 0 {
        serve(data)
    }
    data[0]
}

fn main() {}
