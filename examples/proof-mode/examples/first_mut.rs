//! Borrow the first payload, return its old value and replace it.
//! The caller lends a single root. Its list predicate accounts for the
//! cells beneath that pointer and specifies what must be restored.

#[alaya::module]
pub mod borrow {
    #[logic]
    pub fn unit() -> IProp {
        emp()
    }
    #[logic]
    pub fn unchanged(head: Int, returned: Int, after: Int) -> IProp {
        empty(head == returned && head == after)
    }

    #[logic]
    pub fn list(
        value: fn(Int, Int) -> IProp,
        link: fn(Int, Int) -> IProp,
        h: Int,
        xs: List<Int>,
    ) -> IProp {
        match xs {
            Nil => empty(h == 0),
            Cons(x, tail) => sep(
                empty(0 < h),
                sep(
                    value(h, x),
                    some_of(|next: Int| sep(link(h, next), list(value, link, next, tail))),
                ),
            ),
        }
    }
    #[logic]
    pub fn before(
        value: fn(Int, Int) -> IProp,
        link: fn(Int, Int) -> IProp,
        h: Int,
        n: Int,
        xs: List<Int>,
    ) -> IProp {
        list(value, link, h, xs)
    }

    #[logic]
    pub fn changed(
        value: fn(Int, Int) -> IProp,
        link: fn(Int, Int) -> IProp,
        h: Int,
        n: Int,
        xs: List<Int>,
        old: Int,
    ) -> IProp {
        match xs {
            Nil => sep(empty(old == 0), list(value, link, h, nil())),
            Cons(x, tail) => sep(empty(old == x), list(value, link, h, cons(n, tail))),
        }
    }

    #[logic]
    pub fn after(
        value: fn(Int, Int) -> IProp,
        link: fn(Int, Int) -> IProp,
        h: Int,
        now: Int,
        n: Int,
        xs: List<Int>,
        old: Int,
    ) -> IProp {
        sep(empty(h == now), changed(value, link, h, n, xs, old))
    }

    // No field to borrow. An empty list returns zero.
    pub fn absent(
        value: fn(Int, Int) -> IProp,
        link: fn(Int, Int) -> IProp,
        h: Int,
        n: Int,
        xs: List<Int>,
        null: proof!(h == 0),
    ) -> proof!(entails(
        before(value, link, h, n, xs),
        changed(value, link, h, n, xs, 0)
    )) {
        match xs {
            #[given(shape)]
            Nil => |state| {
                let nodes = unfold(state);
                let empty_list = rewrite(shape, nodes);
                rewrite(shape, fold((empty_by(Eq::refl(ofNat(0))), empty_list)))
            },
            #[given(shape)]
            Cons(x, tail) => |state| {
                let nodes = unfold(state);
                let whole = rewrite(shape, nodes);
                let (addr, rest) = unfold(whole);
                let pos = learn(addr);
                False::elim(Int::ne_of_lt(pos, null))
            },
        }
    }

    // Keep the link and the entire tail in the wand. Rebuilding the
    // list requires the cell containing the replacement value.
    pub fn present(
        value: fn(Int, Int) -> IProp,
        link: fn(Int, Int) -> IProp,
        h: Int,
        n: Int,
        xs: List<Int>,
        live: proof!(0 < h),
    ) -> proof!(entails(
        before(value, link, h, n, xs),
        some_of(|x: Int| sep(
            value(h, x),
            wand(value(h, n), changed(value, link, h, n, xs, x))
        ))
    )) {
        match xs {
            #[given(shape)]
            Nil => |state| {
                let nodes = unfold(state);
                let whole = rewrite(shape, nodes);
                let end = unfold(whole);
                let null = learn(end);
                False::elim(Int::ne_of_lt(live, null))
            },
            #[given(shape)]
            Cons(x, tail) => |state| {
                let nodes = unfold(state);
                let whole = rewrite(shape, nodes);
                let (addr, cell, rest) = unfold(whole);
                witness(
                    x,
                    (cell, {
                        let written = intro_wand();
                        rewrite(
                            shape,
                            fold((empty_by(Eq::refl(x)), fold((addr, written, rest)))),
                        )
                    }),
                )
            },
        }
    }
}

// The value starts at byte zero even when its layout is opaque.
#[repr(C)]
pub struct Node<T> {
    pub value: T,
    pub next: List<T>,
}
pub type List<T> = Option<Box<Node<T>>>;

#[alaya::total]
#[alaya::spatial]
#[requires(borrow::unit())]
#[ensures(borrow::unchanged(*xs, result, final_value(*xs)))]
pub fn first_mut<T>(xs: &mut List<T>) -> Option<&mut T> {
    match xs {
        None => None,
        Some(node) => Some(&mut node.value),
    }
}

#[alaya::total]
#[alaya::spatial(initial)]
#[requires(borrow::before(cells(xs.value), cells(xs.next), *xs, n, initial))]
#[ensures(borrow::after(cells(xs.value), cells(xs.next), *xs, final_value(*xs), n, initial, result))]
#[using(borrow::absent, borrow::present)]
pub fn update(xs: &mut List<u16>, n: u16) -> u16 {
    match first_mut(xs) {
        None => 0,
        Some(slot) => {
            let old = *slot;
            *slot = n;
            old
        }
    }
}

fn main() {}
