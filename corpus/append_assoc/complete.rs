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
                append(append(xs, ys), zs) == append(ys, zs)
                    => Eq::congr(Eq::congr(Eq::refl(append::<A>), List::nil_append(ys)), Eq::refl(zs));
                _ == append(xs, append(ys, zs)) => Eq::symm(List::nil_append(append(ys, zs)));
            },
            Cons(x, tail) => {
                let ih = append_assoc(tail, ys, zs);
                calc! {
                    append(append(xs, ys), zs) == append(cons(x, append(tail, ys)), zs)
                        => Eq::congr(Eq::congr(Eq::refl(append::<A>), List::cons_append(x, tail, ys)), Eq::refl(zs));
                    _ == cons(x, append(append(tail, ys), zs)) => List::cons_append(x, append(tail, ys), zs);
                    _ == cons(x, append(tail, append(ys, zs))) => Eq::congr(Eq::refl(cons(x)), ih);
                    _ == append(xs, append(ys, zs)) => Eq::symm(List::cons_append(x, tail, append(ys, zs)));
                }
            }
        }
    }
}
