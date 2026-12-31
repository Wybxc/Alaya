//! These field contracts own the cell across each call. A concurrently
//! shared cell needs a protocol that can tolerate other threads' steps.

use std::sync::atomic::{AtomicU32, Ordering};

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

fn main() {}
