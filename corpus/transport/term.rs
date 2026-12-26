#[svr_proof::module]
pub mod induction {
    #[decreases(xs)]
    pub fn filter_length_le<A>(
        keep: fn(A) -> Bool,
        xs: List<A>,
    ) -> proof!(length(filter(keep, xs)) <= length(xs)) {
        match xs {
            Nil => transport(Eq::lift(List::filter_nil(keep)), Nat::le_refl(length(xs))),
            Cons(x, tail) => {
                let ih = filter_length_le(keep, tail);
                let rest = filter(keep, tail);
                let yes = cons(x, rest);
                let split = List::filter_cons(keep, x, tail);
                let total = List::length_cons(x, tail);

                match keep(x) {
                    #[given(included)]
                    true => {
                        let size = calc! {
                            length(filter(keep, xs)) == length(Bool::cases(yes, rest, keep(x)))
                                => Eq::lift(split);
                            _ == length(Bool::cases(yes, rest, true)) => Eq::lift(included);
                            _ == length(yes) => Eq::lift(Bool::cases_true(yes, rest));
                            _ == succ(length(rest)) => List::length_cons(x, rest);
                        };
                        transport(Eq::lift(size, total), Nat::succ_le_succ(ih))
                    }
                    #[given(excluded)]
                    false => {
                        let size = calc! {
                            length(filter(keep, xs)) == length(Bool::cases(yes, rest, keep(x)))
                                => Eq::lift(split);
                            _ == length(Bool::cases(yes, rest, false)) => Eq::lift(excluded);
                            _ == length(rest) => Eq::lift(Bool::cases_false(yes, rest));
                        };
                        transport(Eq::lift(size, total), Nat::le_step(ih))
                    }
                }
            }
        }
    }
}
