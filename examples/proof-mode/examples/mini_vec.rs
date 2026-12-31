//! A typed initialized prefix inside one allocation. Only the prefix may
//! be read. The spare bytes, including popped elements, remain owned.
//! The u16 capacity bound is the largest array fitting in isize::MAX.

pub struct MiniVec<T> {
    ptr: *mut T,
    len: usize,
    cap: usize,
}

#[alaya::module]
pub mod sequence {
    #[logic]
    pub fn room(
        block: fn(Int, Int, List<Int>) -> IProp,
        p: Int,
        n: Int,
        c: Int,
        xs: List<Int>,
    ) -> IProp {
        sep(
            empty(n == ofNat(length(xs)) && n < c && c < 4611686018427387904),
            block(p, c, xs),
        )
    }

    #[logic]
    pub fn added(
        block: fn(Int, Int, List<Int>) -> IProp,
        p: Int,
        n: Int,
        c: Int,
        q: Int,
        m: Int,
        d: Int,
        xs: List<Int>,
        x: Int,
    ) -> IProp {
        sep(
            empty(q == p && m == n + 1 && d == c),
            block(p, c, append(xs, cons(x, nil()))),
        )
    }

    #[logic]
    pub fn present(
        block: fn(Int, Int, List<Int>) -> IProp,
        p: Int,
        n: Int,
        c: Int,
        xs: List<Int>,
        x: Int,
    ) -> IProp {
        sep(
            empty(n == ofNat(length(xs)) + 1 && n <= c && c < 4611686018427387904),
            block(p, c, append(xs, cons(x, nil()))),
        )
    }

    #[logic]
    pub fn popped(
        block: fn(Int, Int, List<Int>) -> IProp,
        p: Int,
        n: Int,
        c: Int,
        q: Int,
        m: Int,
        d: Int,
        xs: List<Int>,
        x: Int,
        r: Int,
    ) -> IProp {
        sep(
            empty(q == p && m == n - 1 && d == c && r == x),
            block(p, c, xs),
        )
    }
    #[logic]
    pub fn same(
        block: fn(Int, Int, List<Int>) -> IProp,
        p: Int,
        n: Int,
        c: Int,
        q: Int,
        m: Int,
        d: Int,
        xs: List<Int>,
        x: Int,
        r: Int,
    ) -> IProp {
        sep(empty(q == p && m == n && d == c && r == x), block(p, c, xs))
    }

    #[logic]
    pub fn replaced(
        block: fn(Int, Int, List<Int>) -> IProp,
        p: Int,
        n: Int,
        c: Int,
        q: Int,
        m: Int,
        d: Int,
        xs: List<Int>,
        x: Int,
        z: Int,
        r: Int,
    ) -> IProp {
        sep(
            empty(q == p && m == n && d == c && r == x),
            block(p, c, append(xs, cons(z, nil()))),
        )
    }
}

#[alaya::spatial(xs)]
#[requires(sequence::room(buffer(b.ptr), b.ptr, b.len, b.cap, xs))]
#[ensures(sequence::added(
    buffer(b.ptr), b.ptr, b.len, b.cap,
    final_value(b.ptr), final_value(b.len), final_value(b.cap), xs, x
))]
pub fn push(b: &mut MiniVec<u16>, x: u16) {
    assert!(b.len < b.cap);
    // SAFETY: the length is the index of the first spare cell.
    unsafe {
        b.ptr.wrapping_add(b.len).write(x);
    }
    b.len += 1;
}

#[alaya::spatial(xs, x)]
#[requires(sequence::present(buffer(b.ptr), b.ptr, b.len, b.cap, xs, x))]
#[ensures(sequence::popped(
    buffer(b.ptr), b.ptr, b.len, b.cap,
    final_value(b.ptr), final_value(b.len), final_value(b.cap), xs, x, result
))]
pub fn pop(b: &mut MiniVec<u16>) -> u16 {
    assert!(b.len > 0);
    b.len -= 1;
    // SAFETY: the old last cell is initialized and remains allocated.
    unsafe { b.ptr.wrapping_add(b.len).read() }
}

#[alaya::total]
#[alaya::spatial(xs)]
#[requires(sequence::room(buffer(b.ptr), b.ptr, b.len, b.cap, xs))]
#[ensures(sequence::same(
    buffer(b.ptr), b.ptr, b.len, b.cap,
    final_value(b.ptr), final_value(b.len), final_value(b.cap), xs, x, result
))]
pub fn push_pop(b: &mut MiniVec<u16>, x: u16) -> u16 {
    push(b, x);
    pop(b)
}

#[alaya::spatial(xs, x)]
#[requires(sequence::present(buffer(b.ptr), b.ptr, b.len, b.cap, xs, x))]
#[ensures(sequence::replaced(
    buffer(b.ptr), b.ptr, b.len, b.cap,
    final_value(b.ptr), final_value(b.len), final_value(b.cap), xs, x, z, result
))]
pub fn replace_last(b: &mut MiniVec<u16>, z: u16) -> u16 {
    assert!(b.len > 0);
    let p = b.ptr.wrapping_add(b.len - 1);
    // SAFETY: both accesses select the same live last cell.
    unsafe {
        let old = p.read();
        p.write(z);
        old
    }
}

fn main() {}
