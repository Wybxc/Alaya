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
pub fn serve(data: &mut [u16]) {
    #[invariant(service::ready(cells(data), data.len()))]
    loop {
        data[0] = 1;
        data[0] = 0;
    }
}

fn main() {}
