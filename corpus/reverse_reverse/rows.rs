#[svr_proof::module]
pub mod fundamentals {
    #[decreases(xs)]
    pub fn append_assoc<A>(
        xs: List<A>,
        ys: List<A>,
        zs: List<A>,
    ) -> Proof<{ append(append(xs, ys), zs) == append(xs, append(ys, zs)) }> {
        match xs {
            Nil => auto(),
            Cons(_, tail) => {
                let ih = append_assoc(tail, ys, zs);
                auto()
            }
        }
    }

    #[decreases(xs)]
    fn reverse_append<A>(
        xs: List<A>,
        ys: List<A>,
    ) -> Proof<{ reverse(append(xs, ys)) == append(reverse(ys), reverse(xs)) }> {
        match xs {
            Nil => auto(),
            Cons(x, tail) => {
                let ih = reverse_append(tail, ys);
                let regroup = append_assoc(reverse(ys), reverse(tail), cons(x, nil()));
                auto()
            }
        }
    }

    #[decreases(xs)]
    pub fn reverse_reverse<A>(xs: List<A>) -> Proof<{ reverse(reverse(xs)) == xs }> {
        match xs {
            Nil => auto(),
            Cons(x, tail) => {
                let one = cons(x, nil());
                let ih = reverse_reverse(tail);
                calc! {
                    reverse(reverse(xs)) == reverse(append(reverse(tail), one)) => auto();
                    reverse(append(reverse(tail), one)) == append(reverse(one), reverse(reverse(tail)))
                        => reverse_append(reverse(tail), one);
                    append(reverse(one), reverse(reverse(tail))) == cons(x, tail) => auto();
                }
            }
        }
    }
}
