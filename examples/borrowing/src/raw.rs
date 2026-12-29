#[alaya::ensures(p.0 == old(p.0) && p.1 == old(p.1))]
#[alaya::ensures(*result >= p.0 && *result >= p.1)]
pub fn larger_mut(p: &mut (i32, i32)) -> &mut i32 {
    let chosen = if p.0 >= p.1 {
        &raw mut p.0
    } else {
        &raw mut p.1
    };
    // SAFETY: chosen projects a live field of the unique input borrow.
    // The parent remains inaccessible while the returned borrow lives.
    unsafe { &mut *chosen }
}
