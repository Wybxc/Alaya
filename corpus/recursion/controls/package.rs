#[svr_proof::module]
pub mod packs {
    #[decreases(xs)]
    pub fn carry<A>(
        xs: List<A>,
        r: fn(A) -> Prop,
        found: exists!(a: A, r(a)),
    ) -> exists!(a: A, r(a)) {
        match xs {
            Nil => found,
            Cons(_, tail) => {
                let next = carry(tail, r, found);
                next
            }
        }
    }
}
