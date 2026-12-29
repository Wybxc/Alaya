#[alaya::ensures(p.0 == old(p.0) && p.1 == old(p.1))]
#[alaya::ensures(refers_to(result, p.0))]
pub fn first(p: &mut (i32, i32)) -> &mut i32 {
    &mut p.0
}
