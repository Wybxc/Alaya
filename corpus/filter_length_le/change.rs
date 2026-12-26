#[svr_proof::module]
pub mod induction {
    #[decreases(xs)]
    pub fn filter_length_le<A>(
        keep: fn(A) -> Bool,
        xs: List<A>,
    ) -> proof!(length(filter(keep, xs)) <= length(xs)) {
        match xs {
            Nil => auto(),
            Cons(x, tail) => {
                let ih = filter_length_le(keep, tail);
                match keep(x) {
                    true => {
                        let both_grow = Nat::succ_le_succ(ih);
                        auto()
                    }
                    false => {
                        let only_input_grows = Nat::le_step(ih);
                        auto()
                    }
                }
            }
        }
    }
}
