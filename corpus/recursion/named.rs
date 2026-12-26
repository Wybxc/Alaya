#[svr_proof::module]
pub mod structural {
    #[decreases(xs)]
    pub fn append_assoc<A>(
        xs: List<A>,
        ys: List<A>,
        zs: List<A>,
    ) -> proof!(append(append(xs, ys), zs) == append(xs, append(ys, zs))) {
        match xs {
            Nil => calc! {
                append(append(xs, ys), zs) == append(ys, zs) => Eq::lift(List::nil_append(ys));
                _ == append(xs, append(ys, zs)) => Eq::symm(List::nil_append(append(ys, zs)));
            },
            Cons(x, tail) => {
                let ih: proof!(append(append(tail, ys), zs) == append(tail, append(ys, zs))) =
                    append_assoc(tail, ys, zs);
                calc! {
                    append(append(xs, ys), zs) == append(cons(x, append(tail, ys)), zs)
                        => Eq::lift(List::cons_append(x, tail, ys));
                    _ == cons(x, append(append(tail, ys), zs))
                        => List::cons_append(x, append(tail, ys), zs);
                    _ == cons(x, append(tail, append(ys, zs))) => Eq::lift(ih);
                    _ == append(xs, append(ys, zs))
                        => Eq::symm(List::cons_append(x, tail, append(ys, zs)));
                }
            }
        }
    }

    #[decreases(xs)]
    fn reverse_append<A>(
        xs: List<A>,
        ys: List<A>,
    ) -> proof!(reverse(append(xs, ys)) == append(reverse(ys), reverse(xs))) {
        match xs {
            Nil => calc! {
                reverse(append(xs, ys)) == reverse(ys) => Eq::lift(List::nil_append(ys));
                _ == append(reverse(ys), nil()) => Eq::symm(List::append_nil(reverse(ys)));
                _ == append(reverse(ys), reverse(xs))
                    => Eq::lift(Eq::symm(List::reverse_nil::<A>()));
            },
            Cons(x, tail) => {
                let one = cons(x, nil());
                let ih: proof!(reverse(append(tail, ys)) == append(reverse(ys), reverse(tail))) =
                    reverse_append(tail, ys);
                calc! {
                    reverse(append(xs, ys)) == reverse(cons(x, append(tail, ys)))
                        => Eq::lift(List::cons_append(x, tail, ys));
                    _ == append(reverse(append(tail, ys)), one)
                        => List::reverse_cons(x, append(tail, ys));
                    _ == append(append(reverse(ys), reverse(tail)), one) => Eq::lift(ih);
                    _ == append(reverse(ys), append(reverse(tail), one))
                        => append_assoc(reverse(ys), reverse(tail), one);
                    _ == append(reverse(ys), reverse(xs))
                        => Eq::lift(Eq::symm(List::reverse_cons(x, tail)));
                }
            }
        }
    }

    #[decreases(xs)]
    pub fn reverse_reverse<A>(xs: List<A>) -> proof!(reverse(reverse(xs)) == xs) {
        match xs {
            Nil => Eq::trans(Eq::lift(List::reverse_nil::<A>()), List::reverse_nil::<A>()),
            Cons(x, tail) => {
                let one = cons(x, nil());
                let ih: proof!(reverse(reverse(tail)) == tail) = reverse_reverse(tail);
                let single = calc! {
                    reverse(one) == append(reverse(nil()), one) => List::reverse_cons(x, nil());
                    _ == append(nil(), one) => Eq::lift(List::reverse_nil::<A>());
                    _ == one => List::nil_append(one);
                };
                calc! {
                    reverse(reverse(xs)) == reverse(append(reverse(tail), one))
                        => Eq::lift(List::reverse_cons(x, tail));
                    _ == append(reverse(one), reverse(reverse(tail)))
                        => reverse_append(reverse(tail), one);
                    _ == append(one, tail) => Eq::lift(single, ih);
                    _ == cons(x, append(nil(), tail)) => List::cons_append(x, nil(), tail);
                    _ == xs => Eq::lift(List::nil_append(tail));
                }
            }
        }
    }
}
