//! These field contracts own the cell across each call. A concurrently
//! shared cell needs a protocol that can tolerate other threads' steps.

use std::sync::atomic::{AtomicI8, AtomicI16, AtomicU8, AtomicU32, Ordering};

#[alaya::ensures(result.model() == old(cell.model()) && cell.model() == result.model())]
pub fn read(cell: &AtomicU32) -> u32 {
    cell.load(Ordering::SeqCst)
}

#[alaya::ensures(cell.model() == value.model())]
pub fn write(cell: &AtomicU32, value: u32) {
    cell.store(value, Ordering::SeqCst);
}

#[alaya::total]
#[alaya::ensures(result.0.model() == old(cell.model()) && result.1 == value)]
#[alaya::ensures(cell.model() == value.model())]
pub fn replace_and_read(cell: &AtomicU32, value: u32) -> (u32, u32) {
    let reader = cell;
    let old = read(reader);
    write(cell, value);
    (old, read(reader))
}

#[alaya::ensures(result.model() == old(cell.model()) && cell.model() == x.model())]
pub fn exchange(cell: &AtomicI16, x: i16) -> i16 {
    cell.swap(x, Ordering::SeqCst)
}

#[alaya::total]
#[alaya::ensures(result.model() == old(cell.model()))]
#[alaya::ensures(cell.model() == result.model() + 2 || cell.model() == result.model() - 254)]
pub fn increment(cell: &AtomicU8) -> u8 {
    cell.fetch_add(2, Ordering::SeqCst)
}

#[alaya::ensures(result.model() == old(cell.model()))]
#[alaya::ensures(cell.model() == result.model() - 1 || cell.model() == 255 && result == 0)]
pub fn decrement(cell: &AtomicU8) -> u8 {
    cell.fetch_sub(1, Ordering::SeqCst)
}

#[alaya::ensures(result.model() == old(cell.model()))]
#[alaya::ensures(cell.model() == result.model() + 2 || cell.model() == result.model() - 254)]
pub fn increment_signed(cell: &AtomicI8) -> i8 {
    cell.fetch_add(2, Ordering::SeqCst)
}

/// A persistent service updates one atomic cell on every iteration.
pub fn tick_forever(cell: &AtomicU8) -> ! {
    loop {
        cell.fetch_add(2, Ordering::SeqCst);
    }
}

fn main() {}
