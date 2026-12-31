//! A typed initialized prefix inside one allocation. Only the prefix may
//! be read. The spare bytes, including popped elements, remain owned.
//! The u16 capacity bound is the largest array fitting in isize::MAX.

pub struct MiniVec<T: Copy> {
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

    #[logic]
    pub fn initialized(
        block: fn(Int, Int, List<Int>) -> IProp,
        p: Int,
        n: Int,
        c: Int,
        xs: List<Int>,
    ) -> IProp {
        sep(
            empty(n == ofNat(length(xs)) && n <= c && c < 4611686018427387904),
            block(p, c, xs),
        )
    }

    #[logic]
    pub fn element(
        block: fn(Int, Int, List<Int>) -> IProp,
        p: Int,
        n: Int,
        c: Int,
        q: Int,
        m: Int,
        d: Int,
        i: Int,
        r: Int,
        xs: List<Int>,
    ) -> IProp {
        sep(
            empty(
                q == p
                    && m == n
                    && d == c
                    && ((i < n && 0 < r && r == p + i * 2) || (n <= i && r == 0)),
            ),
            block(p, c, xs),
        )
    }

    #[logic]
    pub fn at_index(
        block: fn(Int, Int, List<Int>) -> IProp,
        p: Int,
        n: Int,
        c: Int,
        i: Int,
        before: List<Int>,
        x: Int,
        tail: List<Int>,
    ) -> IProp {
        sep(
            empty(
                i == ofNat(length(before))
                    && n == ofNat(length(append(before, cons(x, tail))))
                    && n <= c
                    && c < 4611686018427387904,
            ),
            block(p, c, append(before, cons(x, tail))),
        )
    }

    #[logic]
    pub fn updated(
        block: fn(Int, Int, List<Int>) -> IProp,
        p: Int,
        n: Int,
        c: Int,
        q: Int,
        m: Int,
        d: Int,
        before: List<Int>,
        x: Int,
        tail: List<Int>,
        z: Int,
        r: Int,
    ) -> IProp {
        sep(
            empty(q == p && m == n && d == c && r == x),
            block(p, c, append(before, cons(z, tail))),
        )
    }

    #[logic]
    pub fn extend(
        block: fn(Int, Int, List<Int>) -> IProp,
        p: Int,
        l: Int,
        c: Int,
        n: Int,
        xs: List<Int>,
    ) -> IProp {
        sep(
            empty(0 < c && l == ofNat(length(xs)) && l <= c && c < n && n < 4611686018427387904),
            block(p, c, xs),
        )
    }

    #[logic]
    pub fn grown(
        block: fn(Int, Int, List<Int>) -> IProp,
        l: Int,
        n: Int,
        q: Int,
        m: Int,
        d: Int,
        xs: List<Int>,
    ) -> IProp {
        sep(empty(0 < q && m == l && d == n), block(q, d, xs))
    }

    #[logic]
    pub fn fits(n: Int) -> IProp {
        empty(0 < n && n < 4611686018427387904)
    }

    #[logic]
    pub fn fresh(a: fn(Int, Int, List<Int>) -> IProp, n: Int, p: Int, l: Int, c: Int) -> IProp {
        sep(empty(0 < p && l == 0 && c == n), a(p, c, nil()))
    }

    #[logic]
    pub fn live(a: fn(Int, Int, List<Int>) -> IProp, p: Int, c: Int, xs: List<Int>) -> IProp {
        sep(empty(0 < c && c < 4611686018427387904), a(p, c, xs))
    }

    #[logic]
    pub fn pair(
        a: fn(Int, Int, List<Int>) -> IProp,
        p: Int,
        c: Int,
        xs: List<Int>,
        b: fn(Int, Int, List<Int>) -> IProp,
        q: Int,
        d: Int,
        ys: List<Int>,
    ) -> IProp {
        sep(live(a, p, c, xs), live(b, q, d, ys))
    }

    #[logic]
    pub fn unit() -> IProp {
        emp()
    }

    #[logic]
    pub fn finished(n: Int, raised: Int) -> IProp {
        empty((n == 0 && raised == 1) || (0 < n && raised == 0))
    }

    #[logic]
    pub fn measured(n: Int, raised: Int, value: Int) -> IProp {
        empty(((n == 0 && raised == 1) || (0 < n && raised == 0)) && value == n)
    }

    #[logic]
    pub fn released() -> IProp {
        empty(0 == 0)
    }

    #[logic]
    pub fn returned(x: Int, r: Int) -> IProp {
        empty(r == x)
    }
}

#[alaya::specialize(T = u16)]
#[alaya::spatial(xs)]
#[requires(sequence::room(buffer(b.ptr), b.ptr, b.len, b.cap, xs))]
#[ensures(sequence::added(
    buffer(b.ptr), b.ptr, b.len, b.cap,
    final_value(b.ptr), final_value(b.len), final_value(b.cap), xs, x
))]
pub fn push<T: Copy>(b: &mut MiniVec<T>, x: T) {
    assert!(b.len < b.cap);
    // SAFETY: the length is the index of the first spare cell.
    unsafe {
        b.ptr.wrapping_add(b.len).write(x);
    }
    b.len += 1;
}

#[alaya::specialize(T = u16)]
#[alaya::spatial(xs, x)]
#[requires(sequence::present(buffer(b.ptr), b.ptr, b.len, b.cap, xs, x))]
#[ensures(sequence::popped(
    buffer(b.ptr), b.ptr, b.len, b.cap,
    final_value(b.ptr), final_value(b.len), final_value(b.cap), xs, x, result
))]
pub fn pop<T: Copy>(b: &mut MiniVec<T>) -> T {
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

#[alaya::spatial]
#[requires(sequence::fits(n))]
#[ensures(sequence::fresh(buffer(result.ptr), n, result.ptr, result.len, result.cap))]
pub fn with_capacity(n: usize) -> MiniVec<u16> {
    assert!(n > 0);
    let layout = std::alloc::Layout::array::<u16>(n).unwrap();
    // SAFETY: the nonzero count and successful layout check give a valid request.
    let ptr = unsafe { std::alloc::alloc(layout).cast::<u16>() };
    assert!(!ptr.is_null());
    MiniVec {
        ptr,
        len: 0,
        cap: n,
    }
}

impl<T: Copy> Drop for MiniVec<T> {
    #[alaya::specialize(T = u16)]
    #[alaya::spatial(xs)]
    #[requires(sequence::live(buffer(self.ptr), self.ptr, self.cap, xs))]
    #[ensures(sequence::released())]
    fn drop(&mut self) {
        let layout = std::alloc::Layout::array::<T>(self.cap).unwrap();
        // SAFETY: the ticket owns the whole allocation with the original
        // capacity. Copy elements need no individual drop glue.
        unsafe { std::alloc::dealloc(self.ptr.cast(), layout) }
    }
}

#[alaya::spatial(xs)]
#[requires(sequence::live(buffer(b.ptr), b.ptr, b.cap, xs))]
#[ensures(sequence::released())]
pub fn destroy(b: MiniVec<u16>) {
    drop(b);
}

#[alaya::total]
#[alaya::spatial]
#[requires(sequence::fits(n))]
#[ensures(sequence::returned(x, result))]
pub fn round_trip(n: usize, x: u16) -> u16 {
    let mut b = with_capacity(n);
    // The vector is destroyed on the return edge.
    push_pop(&mut b, x)
}

#[alaya::spatial(xs)]
#[requires(sequence::extend(buffer(b.ptr), b.ptr, b.len, b.cap, n, xs))]
#[ensures(sequence::grown(buffer(b.ptr), b.len, n, final_value(b.ptr), final_value(b.len), final_value(b.cap), xs))]
pub fn grow(b: &mut MiniVec<u16>, n: usize) {
    assert!(n > b.cap);
    let mut new = with_capacity(n);
    // SAFETY: the two live allocations are disjoint. Exactly len elements
    // have been initialized, and all fit in the destination.
    unsafe {
        std::ptr::copy_nonoverlapping(b.ptr, new.ptr, b.len);
    }
    new.len = b.len;
    // Drop the original allocation before moving the replacement into b.
    *b = new;
}

#[alaya::specialize(T = u16)]
#[alaya::spatial(xs)]
#[requires(sequence::initialized(buffer(b.ptr), b.ptr, b.len, b.cap, xs))]
#[ensures(sequence::element(
    buffer(b.ptr), b.ptr, b.len, b.cap, final_value(b.ptr), final_value(b.len), final_value(b.cap), i, result, xs
))]
pub fn get_mut<T: Copy>(b: &mut MiniVec<T>, i: usize) -> Option<&mut T> {
    if i >= b.len {
        None
    } else {
        // SAFETY: i is in the initialized prefix and the exclusive
        // loan of the vector lasts through all uses of this element.
        Some(unsafe { &mut *b.ptr.wrapping_add(i) })
    }
}

#[alaya::total]
#[alaya::spatial(before, x, tail)]
#[requires(sequence::at_index(buffer(b.ptr), b.ptr, b.len, b.cap, i, before, x, tail))]
#[ensures(sequence::updated(
    buffer(b.ptr), b.ptr, b.len, b.cap, final_value(b.ptr), final_value(b.len), final_value(b.cap), before, x, tail, z, result
))]
pub fn replace_at(b: &mut MiniVec<u16>, i: usize, z: u16) -> u16 {
    match get_mut(b, i) {
        Some(p) => {
            let old = *p;
            *p = z;
            old
        }
        None => 0,
    }
}

#[alaya::may_unwind]
#[alaya::spatial]
#[requires(sequence::unit())]
#[ensures(sequence::measured(n, unwound(), result_or_zero()))]
pub fn require_present(n: usize) -> usize {
    assert!(n > 0);
    n
}

// Both the return edge and rustc's unwind cleanup have to run Drop.
// The postcondition accounts for the exit and retains no allocation.
#[alaya::total]
#[alaya::may_unwind]
#[alaya::spatial(xs)]
#[requires(sequence::live(buffer(b.ptr), b.ptr, b.cap, xs))]
#[ensures(sequence::measured(b.len, unwound(), result_or_zero()))]
pub fn discard_checked(b: MiniVec<u16>) -> usize {
    require_present(b.len)
}

/// The first field may already have moved when cleanup starts.
/// The second vector is nested one level deeper inside the tuple.
pub struct Batch {
    pub first: MiniVec<u16>,
    pub rest: (bool, MiniVec<u16>),
}

#[alaya::may_unwind]
#[alaya::total]
#[alaya::spatial(xs, ys)]
#[requires(sequence::pair(
    buffer(batch.first.ptr), batch.first.ptr, batch.first.cap, xs,
    buffer(batch.rest.1.ptr), batch.rest.1.ptr, batch.rest.1.cap, ys
))]
#[ensures(sequence::finished(batch.rest.1.len, unwound()))]
pub fn discard_batch(batch: Batch) {
    if batch.rest.0 {
        drop(batch.first);
    }
    require_present(batch.rest.1.len);
}

/// Close the channel before Rust drops its two independent buffers.
pub struct Channel {
    pub incoming: MiniVec<u16>,
    pub open: bool,
    pub outgoing: MiniVec<u16>,
}

impl Drop for Channel {
    #[alaya::total]
    fn drop(&mut self) {
        self.open = false;
    }
}

#[alaya::may_unwind]
#[alaya::total]
#[alaya::spatial(xs, ys)]
#[requires(sequence::pair(
    buffer(channel.incoming.ptr), channel.incoming.ptr, channel.incoming.cap, xs,
    buffer(channel.outgoing.ptr), channel.outgoing.ptr, channel.outgoing.cap, ys
))]
#[ensures(sequence::finished(channel.outgoing.len, unwound()))]
pub fn disconnect(channel: Channel) {
    require_present(channel.outgoing.len);
}

fn main() {}
