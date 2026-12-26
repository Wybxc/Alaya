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
                let attach: proof!(
                    cons(x, append(append(tail, ys), zs)) == cons(x, append(tail, append(ys, zs)))
                ) = Eq::congr(Eq::refl(cons(x)), ih);
                auto()
            }
        }
    }
}
