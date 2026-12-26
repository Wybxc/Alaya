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
            Cons(_, tail) => {
                let ih = append_assoc(tail, ys, zs);
                auto()
            }
        }
    }
}
