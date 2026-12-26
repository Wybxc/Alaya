#[svr_proof::module]
pub mod higher {
    #[decreases(xs)]
    pub fn reuse(xs: List<Int>, p: Prop, hp: proof!(p)) -> proof!(p) {
        match xs {
            Nil => hp,
            Cons(_, tail) => {
                fn each(q: Prop, hq: proof!(q)) -> proof!(q) {
                    reuse(tail, q, hq)
                }
                each(p, hp)
            }
        }
    }
}
