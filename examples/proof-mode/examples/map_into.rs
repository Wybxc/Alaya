//! A left-to-right map into a second slice. Each invocation returns the
//! preceding input (or the seed) and stores its own input for the next call.
#[alaya::module]
pub mod sequence {
    // The destination starts initialized, with arbitrary old contents.
    #[logic]
    pub fn pending(
        src: fn(Int, Int) -> IProp,
        dst: fn(Int, Int) -> IProp,
        n: Int,
        m: Int,
        i: Int,
        carry: Int,
        last: Int,
        todo: List<Int>,
    ) -> IProp {
        match todo {
            Nil => sep(empty(i == n), empty(carry == last)),
            Cons(x, tail) => some_of(|old: Int| {
                sep(
                    empty(i < n),
                    sep(
                        empty(i < m),
                        sep(
                            src(i, x),
                            sep(dst(i, old), pending(src, dst, n, m, i + 1, x, last, tail)),
                        ),
                    ),
                )
            }),
        }
    }

    // The original input is still owned. Its last value moves to the
    // closure environment and all the others move one position right.
    #[logic]
    pub fn mapped(
        src: fn(Int, Int) -> IProp,
        dst: fn(Int, Int) -> IProp,
        n: Int,
        i: Int,
        carry: Int,
        xs: List<Int>,
    ) -> IProp {
        match xs {
            Nil => empty(i == n),
            Cons(x, tail) => sep(
                src(i, x),
                sep(dst(i, carry), mapped(src, dst, n, i + 1, x, tail)),
            ),
        }
    }

    #[logic]
    pub fn before(
        src: fn(Int, Int) -> IProp,
        dst: fn(Int, Int) -> IProp,
        n: Int,
        m: Int,
        carry: Int,
        seed: Int,
        last: Int,
        xs: List<Int>,
    ) -> IProp {
        sep(
            empty(carry == seed),
            pending(src, dst, n, m, 0, carry, last, xs),
        )
    }

    #[logic]
    pub fn after(
        src: fn(Int, Int) -> IProp,
        dst: fn(Int, Int) -> IProp,
        n: Int,
        carry: Int,
        seed: Int,
        last: Int,
        xs: List<Int>,
    ) -> IProp {
        sep(empty(carry == last), mapped(src, dst, n, 0, seed, xs))
    }

    #[logic]
    pub fn cursor(
        src: fn(Int, Int) -> IProp,
        dst: fn(Int, Int) -> IProp,
        n: Int,
        m: Int,
        i: Int,
        carry: Int,
        seed: Int,
        last: Int,
        xs: List<Int>,
        todo: List<Int>,
    ) -> IProp {
        sep(
            pending(src, dst, n, m, i, carry, last, todo),
            wand(
                mapped(src, dst, n, i, carry, todo),
                mapped(src, dst, n, 0, seed, xs),
            ),
        )
    }

    #[logic]
    pub fn remaining(todo: List<Int>) -> Nat {
        length(todo)
    }

    pub fn start(
        src: fn(Int, Int) -> IProp,
        dst: fn(Int, Int) -> IProp,
        n: Int,
        m: Int,
        carry: Int,
        seed: Int,
        last: Int,
        xs: List<Int>,
    ) -> proof!(entails(
        before(src, dst, n, m, carry, seed, last, xs),
        some_of(|todo: List<Int>| cursor(src, dst, n, m, 0, carry, seed, last, xs, todo))
    )) {
        |state| {
            let (initial, unread) = unfold(state);
            let eq = learn(initial);
            witness(
                xs,
                fold((unread, {
                    let all = intro_wand();
                    rewrite(Eq::symm(eq), all)
                })),
            )
        }
    }

    fn end(
        src: fn(Int, Int) -> IProp,
        dst: fn(Int, Int) -> IProp,
        n: Int,
        i: Int,
        carry: Int,
    ) -> proof!(entails(empty(i == n), mapped(src, dst, n, i, carry, nil()))) {
        |eq| fold(eq)
    }

    fn prepend(
        src: fn(Int, Int) -> IProp,
        dst: fn(Int, Int) -> IProp,
        n: Int,
        i: Int,
        carry: Int,
        x: Int,
        tail: List<Int>,
    ) -> proof!(entails(
        sep(
            src(i, x),
            sep(dst(i, carry), mapped(src, dst, n, i + 1, x, tail))
        ),
        mapped(src, dst, n, i, carry, cons(x, tail))
    )) {
        |all| fold(all)
    }

    pub fn finish(
        src: fn(Int, Int) -> IProp,
        dst: fn(Int, Int) -> IProp,
        n: Int,
        m: Int,
        i: Int,
        carry: Int,
        seed: Int,
        last: Int,
        xs: List<Int>,
        todo: List<Int>,
        stop: proof!(n <= i),
    ) -> proof!(entails(
        cursor(src, dst, n, m, i, carry, seed, last, xs, todo),
        after(src, dst, n, carry, seed, last, xs)
    )) {
        match todo {
            #[given(shape)]
            Nil => |state| {
                let (unread, close) = unfold(state);
                let rest = rewrite(shape, unread);
                let restore = rewrite(shape, close);
                let (end_index, result) = unfold(rest);
                let nothing = apply(end(src, dst, n, i, carry), end_index);
                let complete = apply(restore, nothing);
                fold((result, complete))
            },
            #[given(shape)]
            Cons(x, tail) => |state| {
                let (unread, close) = unfold(state);
                let rest = rewrite(shape, unread);
                let (old, bound, others) = unfold(rest);
                let more = learn(bound);
                let bad = Int::lt_of_le_of_lt(stop, more);
                False::elim(Int::ne_of_lt(bad, Eq::refl(n)))
            },
        }
    }

    fn smaller<T>(x: T, tail: List<T>) -> proof!(length(tail) < length(cons(x, tail))) {
        Nat::lt_succ_self(length(tail)).rewrite(List::length_cons(x, tail))
    }

    pub fn step(
        src: fn(Int, Int) -> IProp,
        dst: fn(Int, Int) -> IProp,
        n: Int,
        m: Int,
        i: Int,
        carry: Int,
        seed: Int,
        last: Int,
        xs: List<Int>,
        todo: List<Int>,
        more: proof!(i < n),
    ) -> proof!(entails(
        cursor(src, dst, n, m, i, carry, seed, last, xs, todo),
        some_of(|x: Int| some_of(|old: Int| sep(
            empty(i < m),
            sep(
                src(i, x),
                sep(
                    dst(i, old),
                    wand(
                        sep(src(i, x), dst(i, carry)),
                        some_of(|tail: List<Int>| sep(
                            empty(length(tail) < length(todo)),
                            cursor(src, dst, n, m, i + 1, x, seed, last, xs, tail)
                        ))
                    )
                )
            )
        )))
    )) {
        match todo {
            #[given(shape)]
            Nil => |state| {
                let (unread, close) = unfold(state);
                let rest = rewrite(shape, unread);
                let (end_index, result) = unfold(rest);
                let eq = learn(end_index);
                False::elim(Int::ne_of_lt(more, Eq::symm(eq)))
            },
            #[given(shape)]
            Cons(x, tail) => |state| {
                let (unread, close) = unfold(state);
                let rest = rewrite(shape, unread);
                let restore = rewrite(shape, close);
                let (old, bound, enough, read, target, suffix) = unfold(rest);
                let next = learn(bound);
                let shorter: proof!(length(tail) < length(todo)) = smaller(x, tail).rewrite(shape);
                witness(
                    x,
                    witness(
                        old,
                        (enough, read, target, {
                            let (kept, written) = intro_wand();
                            witness(
                                tail,
                                (
                                    empty_by(shorter),
                                    fold((suffix, {
                                        let done = intro_wand();
                                        let combined = apply(
                                            prepend(src, dst, n, i, carry, x, tail),
                                            kept,
                                            written,
                                            done,
                                        );
                                        let complete = apply(restore, combined);
                                        complete
                                    })),
                                ),
                            )
                        }),
                    ),
                )
            },
        }
    }
}

#[alaya::spatial(seed, last, xs)]
#[requires(sequence::before(cells(data),cells(out),data.len(),out.len(),f.0,seed,last,xs))]
#[ensures(sequence::after(cells(data),cells(out),data.len(),final_value(f.0),seed,last,xs))]
#[using(sequence::start)]
pub fn map<T: Copy, U, F: FnMut(T) -> U>(
    data: &mut [T],
    out: &mut [U],
    #[operation(fn(state: &mut (u32,), value: u16) -> u32)]
    #[total]
    #[ensures(result == old(state.0) && state.0.model() == value.model())]
    f: &mut F,
) {
    let mut i = 0;
    #[invariant(|todo| sequence::cursor(cells(data),cells(out),data.len(),out.len(),i,f.0,seed,last,xs,todo))]
    #[decreases(sequence::remaining(todo))]
    #[using(sequence::step, sequence::finish)]
    while i < data.len() {
        out[i] = f(data[i]);
        i += 1;
    }
}

#[alaya::total]
#[alaya::spatial(last, xs)]
#[requires(sequence::before(cells(data),cells(out),data.len(),out.len(),seed,seed,last,xs))]
#[ensures(sequence::after(cells(data),cells(out),data.len(),result,seed,last,xs))]
pub fn shift(data: &mut [u16], out: &mut [u32], seed: u32) -> u32 {
    let mut carry = seed;
    let mut step = move |x: u16| {
        let old = carry;
        carry = x as u32;
        old
    };
    map(data, out, &mut step);
    step(0)
}

fn main() {}
