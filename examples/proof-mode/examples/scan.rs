//! A right-to-left map with a stateful callback. Reading the input slice
//! followed by the seed gives the same sequence as reading the result
//! followed by the updated slice.
#[alaya::module]
pub mod scan {
    // The unread prefix is stored in reverse order so its head is
    // always the next element to be visited.
    #[logic]
    pub fn incoming(at: fn(Int, Int) -> IProp, n: Int, i: Int, todo: List<Int>) -> IProp {
        match todo {
            Nil => empty(i == 0),
            Cons(x, tail) => sep(
                empty(0 < i),
                sep(
                    empty(i <= n),
                    sep(at(i - 1, x), incoming(at, n, i - 1, tail)),
                ),
            ),
        }
    }

    #[logic]
    pub fn outgoing(at: fn(Int, Int) -> IProp, n: Int, i: Int, done: List<Int>) -> IProp {
        match done {
            Nil => empty(i == n),
            Cons(x, tail) => {
                some_of(|j: Int| sep(empty(i == j - 1), sep(at(i, x), outgoing(at, n, j, tail))))
            }
        }
    }

    #[logic]
    pub fn before(at: fn(Int, Int) -> IProp, n: Int, carry: Int, xs: List<Int>) -> IProp {
        some_of(|todo: List<Int>| {
            sep(
                empty(append(reverse(todo), cons(carry, nil())) == xs),
                incoming(at, n, n, todo),
            )
        })
    }

    #[logic]
    pub fn after(at: fn(Int, Int) -> IProp, n: Int, carry: Int, xs: List<Int>) -> IProp {
        some_of(|done: List<Int>| sep(empty(cons(carry, done) == xs), outgoing(at, n, 0, done)))
    }

    #[logic]
    pub fn split(
        at: fn(Int, Int) -> IProp,
        n: Int,
        i: Int,
        carry: Int,
        xs: List<Int>,
        done: List<Int>,
        todo: List<Int>,
    ) -> IProp {
        sep(
            empty(append(reverse(todo), cons(carry, done)) == xs),
            sep(incoming(at, n, i, todo), outgoing(at, n, i, done)),
        )
    }

    #[logic]
    pub fn remaining(todo: List<Int>) -> Nat {
        length(todo)
    }

    #[decreases(xs)]
    fn regroup<T>(
        xs: List<T>,
        x: T,
        ys: List<T>,
    ) -> proof!(append(append(xs, cons(x, nil())), ys) == append(xs, cons(x, ys))) {
        let one = cons(x, nil());
        match xs {
            Nil => calc! {
                append(append(xs, one), ys) == append(one, ys) by List::nil_append(one);
                _ == cons(x, append(xs, ys)) by List::cons_append(x, xs, ys);
                _ == cons(x, ys) by List::nil_append(ys);
                _ == append(xs, cons(x, ys)) by List::nil_append(cons(x, ys));
            },
            Cons(a, rest) => {
                let ih = regroup(rest, x, ys);
                calc! {
                    append(append(xs, one), ys) == append(cons(a, append(rest, one)), ys)
                        by List::cons_append(a, rest, one);
                    _ == cons(a, append(append(rest, one), ys))
                        by List::cons_append(a, append(rest, one), ys);
                    _ == cons(a, append(rest, cons(x, ys))) by ih;
                    _ == append(xs, cons(x, ys)) by List::cons_append(a, rest, cons(x, ys));
                }
            }
        }
    }

    fn rotate(
        xs: List<Int>,
        done: List<Int>,
        carry: Int,
        x: Int,
        tail: List<Int>,
        initial: proof!(append(reverse(cons(x, tail)), cons(carry, done)) == xs),
    ) -> proof!(append(reverse(tail), cons(x, cons(carry, done))) == xs) {
        calc! {
            append(reverse(tail), cons(x, cons(carry, done)))
                == append(append(reverse(tail),cons(x,nil())),cons(carry, done))
                  by regroup(reverse(tail), x, cons(carry, done));
            _ == append(reverse(cons(x, tail)),cons(carry, done)) by List::reverse_cons(x, tail);
            _ == xs by initial;
        }
    }

    fn smaller<T>(x: T, tail: List<T>) -> proof!(length(tail) < length(cons(x, tail))) {
        Nat::lt_succ_self(length(tail)).rewrite(List::length_cons(x, tail))
    }

    pub fn start(
        at: fn(Int, Int) -> IProp,
        n: Int,
        carry: Int,
        xs: List<Int>,
    ) -> proof!(entails(
        before(at, n, carry, xs),
        some_of(|done: List<Int>| some_of(|todo: List<Int>| split(
            at, n, n, carry, xs, done, todo
        )))
    )) {
        |input| {
            let (todo, eq, unread) = unfold(input);
            witness(
                nil(),
                witness(todo, fold((eq, unread, fold(empty_by(Eq::refl(n)))))),
            )
        }
    }

    pub fn finish(
        at: fn(Int, Int) -> IProp,
        n: Int,
        i: Int,
        carry: Int,
        xs: List<Int>,
        done: List<Int>,
        todo: List<Int>,
        stopped: proof!(i == 0),
    ) -> proof!(entails(
        split(at, n, i, carry, xs, done, todo),
        after(at, n, carry, xs)
    )) {
        match todo {
            #[given(shape)]
            Nil => |state| {
                let (model, rest, output) = unfold(state);
                let pending = rewrite(shape, rest);
                let end = unfold(pending);
                let zero = learn(end);
                let known = rewrite(shape, model);
                let reversed = rewrite(List::reverse_nil::<Int>(), known);
                let eq = rewrite(List::nil_append(cons(carry, done)), reversed);
                fold(witness(done, (eq, rewrite(Eq::symm(zero), output))))
            },
            #[given(shape)]
            Cons(x, tail) => |state| {
                let (model, rest, output) = unfold(state);
                let pending = rewrite(shape, rest);
                let (positive, cells) = unfold(pending);
                let pos = learn(positive);
                False::elim(Int::ne_of_lt(pos, stopped))
            },
        }
    }

    pub fn advance(
        at: fn(Int, Int) -> IProp,
        n: Int,
        i: Int,
        carry: Int,
        xs: List<Int>,
        done: List<Int>,
        todo: List<Int>,
        more: proof!(0 < i),
    ) -> proof!(entails(
        split(at, n, i, carry, xs, done, todo),
        some_of(|x: Int| sep(
            empty(i <= n),
            sep(
                at(i - 1, x),
                wand(
                    at(i - 1, carry),
                    some_of(|front: List<Int>| some_of(|tail: List<Int>| sep(
                        empty(length(tail) < length(todo)),
                        split(at, n, i - 1, x, xs, front, tail)
                    )))
                )
            )
        ))
    )) {
        match todo {
            #[given(shape)]
            Nil => |state| {
                let (model, rest, output) = unfold(state);
                let pending = rewrite(shape, rest);
                let end = unfold(pending);
                let zero = learn(end);
                False::elim(Int::ne_of_lt(more, zero))
            },
            #[given(shape)]
            Cons(x, tail) => |state| {
                let (model, rest, output) = unfold(state);
                let pending = rewrite(shape, rest);
                let (positive, bound, cell, suffix) = unfold(pending);
                let pos = learn(positive);
                let known = rewrite(shape, model);
                let eq = learn(known);
                let shifted = rotate(xs, done, carry, x, tail, eq);
                let shorter: proof!(length(tail) < length(todo)) = smaller(x, tail).rewrite(shape);
                witness(
                    x,
                    (bound, cell, {
                        let written = intro_wand();
                        witness(
                            cons(carry, done),
                            witness(
                                tail,
                                (
                                    empty_by(shorter),
                                    fold((
                                        empty_by(shifted),
                                        suffix,
                                        fold(witness(
                                            i,
                                            (empty_by(Eq::refl(i - 1)), written, output),
                                        )),
                                    )),
                                ),
                            ),
                        )
                    }),
                )
            },
        }
    }
}

#[alaya::spatial(xs)]
#[requires(scan::before(cells(data), data.len(), f.0, xs))]
#[ensures(scan::after(cells(data), data.len(), final_value(f.0), xs))]
#[using(scan::start)]
pub fn map<F: FnMut(u16) -> u16>(
    data: &mut [u16],
    #[operation(fn(state: &mut (u16,), value: u16) -> u16)]
    #[total]
    #[ensures(result == old(state.0) && state.0 == value)]
    f: &mut F,
) {
    let mut i = data.len();
    #[invariant(|done,todo| scan::split(cells(data),data.len(),i,f.0,xs,done,todo))]
    #[decreases(scan::remaining(todo))]
    #[using(scan::advance, scan::finish)]
    while i != 0 {
        i -= 1;
        let x = data[i];
        let y = f(x);
        data[i] = y;
    }
}

#[alaya::total]
#[alaya::spatial(xs)]
#[requires(scan::before(cells(data), data.len(), seed, xs))]
#[ensures(scan::after(cells(data), data.len(), result, xs))]
pub fn shift(data: &mut [u16], seed: u16) -> u16 {
    let mut carry = seed;
    let mut step = move |x: u16| {
        let old = carry;
        carry = x;
        old
    };
    map(data, &mut step);
    step(0)
}

fn main() {}
