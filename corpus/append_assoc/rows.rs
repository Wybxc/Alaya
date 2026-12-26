#[svr_proof::module]
pub mod structural {
    #[decreases(xs)]
    pub fn append_assoc<A>(
        xs: List<A>,
        ys: List<A>,
        zs: List<A>,
    ) -> proof!(append(append(xs, ys), zs) == append(xs, append(ys, zs))) {
        match xs {
            Nil => auto(),
            Cons(x, tail) => {
                let ih = append_assoc(tail, ys, zs);
                calc! {
                    append(append(xs, ys), zs) == cons(x, append(append(tail, ys), zs)) => auto();
                    _ == cons(x, append(tail, append(ys, zs))) => Eq::congr(Eq::refl(cons(x)), ih);
                    _ == append(xs, append(ys, zs)) => auto();
                }
            }
        }
    }
}
