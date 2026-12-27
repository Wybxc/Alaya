use svr_limits::maximum;

pub fn three(a: i32, b: i32, c: i32) -> i32 {
    let mid = maximum(a, b);
    maximum(mid, c)
}
