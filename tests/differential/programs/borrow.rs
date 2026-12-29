use borrowing::{bump_twice, first, increase_max, larger_mut};

fn main() {
    let samples = [i32::MIN, -17, -1, 0, 1, 4, 11, i32::MAX - 1, i32::MAX];
    for x in samples {
        for y in samples {
            for limit in samples {
                let mut p = (x, y);
                let first_index = std::ptr::addr_of!(p.0);
                let which_first = i32::from(!std::ptr::eq(first(&mut p), first_index));
                let first_state = p;
                let which = i32::from(!std::ptr::eq(larger_mut(&mut p), first_index));
                let returned = p;
                if x < i32::MAX && y < i32::MAX {
                    increase_max(&mut p);
                }
                let mut q = (x, y);
                let intermediate = bump_twice(&mut q, limit);
                println!(
                    "{x} {y} {limit} {which_first} {} {} {which} {} {} {} {} {intermediate} {} {}",
                    first_state.0, first_state.1, returned.0, returned.1, p.0, p.1, q.0, q.1
                );
            }
        }
    }
}
