#[alaya::ensures(p.0 == old(p.0) && p.1 == old(p.1))]
#[alaya::ensures(*result >= p.0 && *result >= p.1)]
pub fn larger_mut(p: &mut (i32, i32)) -> &mut i32 {
    if p.0 > p.1 { &mut p.0 } else { &mut p.1 }
}
