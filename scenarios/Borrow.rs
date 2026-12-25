#[ensures(result.old() == max(p.old().0, p.old().1))]
#[ensures(if p.old().0 > p.old().1 {
    p.new() == (result.new(), p.old().1)
} else {
    p.new() == (p.old().0, result.new())
})]
fn larger_mut(p: &mut (i32, i32)) -> &mut i32 {
    if p.0 > p.1 { &mut p.0 } else { &mut p.1 }
}

#[requires(max(p.old().0, p.old().1) < i32::MAX)]
#[ensures(max(p.new().0, p.new().1) == max(p.old().0, p.old().1) + 1)]
fn increase_max(p: &mut (i32, i32)) { *larger_mut(p) += 1; }
