#[svr_proof::module]
pub mod induction {
    #[decreases(xs)]
    pub fn filter_length_le<A>(
        keep: fn(A) -> Bool,
        xs: List<A>,
    ) -> proof!(length(filter(keep, xs)) <= length(xs)) {
        match xs {
            Nil => calc! {
                length(filter(keep, xs)) == length(xs) => Eq::lift(List::filter_nil(keep));
                _ <= length(xs) => Nat::le_refl(length(xs));
            },
            Cons(x, tail) => {
                let rest = filter(keep, tail);
                let with_x = cons(x, rest);
                let selected = Bool::cases(with_x, rest, keep(x));
                let ih = filter_length_le(keep, tail);

                fn either(
                    test: Bool,
                ) -> proof!(length(Bool::cases(with_x, rest, test)) <= succ(length(tail)))
                {
                    let chosen = Bool::cases(with_x, rest, test);
                    match test {
                        #[given(included)]
                        true => calc! {
                            length(chosen) == length(Bool::cases(with_x, rest, true))
                                => Eq::lift(included);
                            _ == length(with_x) => Eq::lift(Bool::cases_true(with_x, rest));
                            _ == succ(length(rest)) => List::length_cons(x, rest);
                            _ <= succ(length(tail)) => Nat::succ_le_succ(ih);
                        },
                        #[given(excluded)]
                        false => calc! {
                            length(chosen) == length(Bool::cases(with_x, rest, false))
                                => Eq::lift(excluded);
                            _ == length(rest) => Eq::lift(Bool::cases_false(with_x, rest));
                            _ <= succ(length(tail)) => Nat::le_step(ih);
                        },
                    }
                }
                calc! {
                    length(filter(keep, xs)) == length(selected)
                        => Eq::lift(List::filter_cons(keep, x, tail));
                    _ <= succ(length(tail)) => either(keep(x));
                    _ == length(xs) => Eq::symm(List::length_cons(x, tail));
                }
            }
        }
    }
}
