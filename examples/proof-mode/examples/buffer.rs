//! The pointer is copyable. Its cells must still be supplied by the caller.
#[alaya::module]
pub mod slot {
    // A valid nonempty u16 buffer fits in isize::MAX bytes.
    #[logic]
    pub fn initialized(at: fn(Int, Int, Int) -> IProp, p: Int, i: Int, x: Int) -> IProp {
        sep(empty(i < 4611686018427387904), at(p, i, x))
    }

    #[logic]
    pub fn changed(
        at: fn(Int, Int, Int) -> IProp,
        p: Int,
        i: Int,
        x: Int,
        v: Int,
        r: Int,
    ) -> IProp {
        sep(empty(r == x), at(p, i, v))
    }

    #[logic]
    pub fn pair(
        at: fn(Int, Int, Int) -> IProp,
        p: Int,
        n: Int,
        cap: Int,
        i: Int,
        x: Int,
        y: Int,
    ) -> IProp {
        sep(
            empty(i + 1 < n && n <= cap && cap < 4611686018427387904),
            sep(at(p, i, x), at(p, i + 1, y)),
        )
    }

    #[logic]
    pub fn done(
        at: fn(Int, Int, Int) -> IProp,
        p: Int,
        n: Int,
        c: Int,
        ptr: Int,
        len: Int,
        cap: Int,
        i: Int,
        x: Int,
        y: Int,
        v: Int,
        r: Int,
    ) -> IProp {
        sep(
            empty(p == ptr && n == len && c == cap && r == x),
            sep(at(p, i, v), at(p, i + 1, y)),
        )
    }
}

/// # Safety
/// The selected u16 must be initialized and available for exclusive access.
#[alaya::spatial(x)]
#[requires(slot::initialized(cells(p), p, i, x))]
#[ensures(slot::changed(cells(p), p, i, x, v, result))]
pub unsafe fn replace_at(p: *mut u16, i: usize, v: u16) -> u16 {
    let q = p;
    unsafe {
        let old = q.wrapping_add(i).read();
        p.wrapping_add(i).write(v);
        old
    }
}

pub struct Buffer<T> {
    pub ptr: *mut T,
    pub len: usize,
    pub capacity: usize,
}

/// # Safety
/// Both cells must be initialized, accessible and disjoint from the descriptor.
#[alaya::total]
#[alaya::spatial(x, y)]
#[requires(slot::pair(cells(b.ptr), b.ptr,b.len,b.capacity,i,x,y))]
#[ensures(slot::done(cells(b.ptr),b.ptr,b.len,b.capacity,final_value(b.ptr),
    final_value(b.len),final_value(b.capacity),i,x,y,v,result))]
pub unsafe fn replace(b: &mut Buffer<u16>, i: usize, v: u16) -> u16 {
    unsafe { replace_at(b.ptr, i, v) }
}

fn main() {}
