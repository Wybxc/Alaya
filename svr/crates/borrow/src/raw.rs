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
