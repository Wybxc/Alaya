//! Reversal of a linked list stored in an arena. Index zero is null.
//! The mathematical sequence records node identities, not just the length.
//! The caller can frame every slot outside the chain.
#[alaya::module]
pub mod chain {
    #[logic]
    pub fn list(at: fn(Int, Int) -> IProp, n: Int, h: Int, xs: List<Int>) -> IProp {
        match xs {
            Nil => empty(h == 0),
            Cons(i, tail) => sep(
                empty(h == i),
                sep(
                    empty(0 < h),
                    sep(
                        empty(h < n),
                        some_of(|next: Int| sep(at(h, next), list(at, n, next, tail))),
                    ),
                ),
            ),
        }
    }

    #[logic]
    pub fn backwards(at: fn(Int, Int) -> IProp, n: Int, h: Int, xs: List<Int>) -> IProp {
        list(at, n, h, reverse(xs))
    }

    #[logic]
    pub fn split_list(
        at: fn(Int, Int) -> IProp,
        n: Int,
        prev: Int,
        h: Int,
        xs: List<Int>,
        done: List<Int>,
        todo: List<Int>,
    ) -> IProp {
        sep(
            empty(append(reverse(todo), done) == reverse(xs)),
            sep(list(at, n, prev, done), list(at, n, h, todo)),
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

    fn move_front(
        xs: List<Int>,
        done: List<Int>,
        h: Int,
        i: Int,
        tail: List<Int>,
        same: proof!(h == i),
        before: proof!(append(reverse(cons(i, tail)), done) == reverse(xs)),
    ) -> proof!(append(reverse(tail), cons(h, done)) == reverse(xs)) {
        calc! {
            append(reverse(tail), cons(h, done)) == append(reverse(tail), cons(i, done)) by same;
            _ == append(append(reverse(tail), cons(i, nil())), done)
                by regroup(reverse(tail), i, done);
            _ == append(reverse(cons(i, tail)), done) by List::reverse_cons(i, tail);
            _ == reverse(xs) by before;
        }
    }

    fn smaller<T>(x: T, tail: List<T>) -> proof!(length(tail) < length(cons(x, tail))) {
        Nat::lt_succ_self(length(tail)).rewrite(List::length_cons(x, tail))
    }

    pub fn start(
        at: fn(Int, Int) -> IProp,
        n: Int,
        h: Int,
        xs: List<Int>,
    ) -> proof!(entails(
        list(at, n, h, xs),
        some_of(|done: List<Int>| some_of(|todo: List<Int>| split_list(
            at, n, 0, h, xs, done, todo
        )))
    )) {
        |original| {
            witness(
                nil::<Int>(),
                witness(
                    xs,
                    split(
                        (),
                        empty_by(List::append_nil(reverse(xs))),
                        split((), fold(empty_by(Eq::refl(ofNat(0)))), original),
                    ),
                ),
            )
        }
    }

    pub fn finish(
        at: fn(Int, Int) -> IProp,
        n: Int,
        prev: Int,
        h: Int,
        xs: List<Int>,
        done: List<Int>,
        todo: List<Int>,
        stopped: proof!(h == 0),
    ) -> proof!(entails(
        split_list(at, n, prev, h, xs, done, todo),
        backwards(at, n, prev, xs)
    )) {
        match todo {
            #[given(shape)]
            Nil => |(model, (front, rest))| {
                let pending = rewrite(shape, rest);
                let end = unfold(pending);
                let null = learn(end);
                let known = rewrite(shape, model);
                let equation = learn(known);
                rewrite(
                    Eq::symm(equation),
                    rewrite(
                        List::reverse_nil::<Int>(),
                        rewrite(List::nil_append(done), front),
                    ),
                )
            },
            #[given(shape)]
            Cons(i, tail) => |(model, (front, rest))| {
                let pending = rewrite(shape, rest);
                let (same, (positive, cells)) = unfold(pending);
                let pos = learn(positive);
                False::elim(Int::ne_of_lt(pos, stopped))
            },
        }
    }

    /// Expose the old link. The continuation needs a cell containing
    /// prev before it can rebuild the next loop assertion.
    pub fn advance(
        at: fn(Int, Int) -> IProp,
        n: Int,
        prev: Int,
        h: Int,
        xs: List<Int>,
        done: List<Int>,
        todo: List<Int>,
        more: proof!(0 < h),
    ) -> proof!(entails(
        split_list(at, n, prev, h, xs, done, todo),
        some_of(|next: Int| sep(
            empty(0 < h),
            sep(
                empty(h < n),
                sep(
                    at(h, next),
                    wand(
                        at(h, prev),
                        some_of(|front: List<Int>| some_of(|rest: List<Int>| sep(
                            empty(length(rest) < length(todo)),
                            split_list(at, n, h, next, xs, front, rest)
                        )))
                    )
                )
            )
        ))
    )) {
        match todo {
            #[given(shape)]
            Nil => |(model, (front, rest))| {
                let pending = rewrite(shape, rest);
                let end = unfold(pending);
                let null = learn(end);
                False::elim(Int::ne_of_lt(more, null))
            },
            #[given(shape)]
            Cons(i, tail) => |(model, (front, rest))| {
                let pending = rewrite(shape, rest);
                let known = rewrite(shape, model);
                let equation = learn(known);
                let (name, (positive, (bound, link))) = unfold(pending);
                let same = learn(name);
                let pos = learn(positive);
                let inside = learn(bound);
                let shifted = move_front(xs, done, h, i, tail, same, equation);
                let shorter: proof!(length(tail) < length(todo)) = smaller(i, tail).rewrite(shape);
                let (next, (cell, suffix)) = unpack(link);

                witness(
                    next,
                    split(
                        (),
                        empty_by(pos),
                        split(
                            (),
                            empty_by(inside),
                            split(cell, cell, {
                                let written = intro_wand();
                                witness(
                                    cons(h, done),
                                    witness(
                                        tail,
                                        split(
                                            (),
                                            empty_by(shorter),
                                            split(
                                                (),
                                                empty_by(shifted),
                                                split(
                                                    (written, front),
                                                    fold(split(
                                                        (),
                                                        empty_by(Eq::refl(h)),
                                                        split(
                                                            (),
                                                            empty_by(pos),
                                                            split(
                                                                (),
                                                                empty_by(inside),
                                                                witness(prev, (written, front)),
                                                            ),
                                                        ),
                                                    )),
                                                    suffix,
                                                ),
                                            ),
                                        ),
                                    ),
                                )
                            }),
                        ),
                    ),
                )
            },
        }
    }
}

#[alaya::spatial(xs)]
#[requires(chain::list(cells(nodes), nodes.len(), head, xs))]
#[ensures(chain::backwards(cells(nodes), nodes.len(), result, xs))]
#[using(chain::start)]
pub fn reverse(nodes: &mut [usize], mut head: usize) -> usize {
    let mut prev = 0;
    #[invariant(|done, todo| chain::split_list(cells(nodes), nodes.len(), prev, head, xs, done, todo))]
    #[decreases(chain::remaining(todo))]
    #[using(chain::advance, chain::finish)]
    while head != 0 {
        let rest = nodes[head];
        nodes[head] = prev;
        prev = head;
        head = rest;
    }
    prev
}

fn main() {}
