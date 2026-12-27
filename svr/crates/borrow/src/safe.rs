pub fn larger_mut(p: &mut (i32, i32)) -> &mut i32 {
    if p.0 > p.1 { &mut p.0 } else { &mut p.1 }
}
