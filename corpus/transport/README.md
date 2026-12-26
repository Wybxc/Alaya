# Where does the inequality enter?

The predicate, list, goal and induction stay the same in all four
programs. Each keeps the proof that the test is true or false at the
branch where it is used. Read across the two cases before looking at the
proof of the individual computations.

## Lift two equalities in one step

<!-- sample term closed -->
[term.rs](term.rs) · **Replayed without search**

```rust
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
```
<!-- /sample -->

The calculations name the two computed sizes. The last line uses both
of them at once. A reader has to know the orientation of `transport`
and reconstruct the two endpoints of the inequality.

## Give the comparison its own calculation

<!-- sample split closed -->
[split.rs](split.rs) · **Replayed without search**

```rust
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
                        calc! {
                            length(filter(keep, xs)) == succ(length(rest)) => size;
                            _ <= succ(length(tail)) => Nat::succ_le_succ(ih);
                            _ == length(xs) => Eq::symm(total);
                        }
                    }
                    #[given(excluded)]
                    false => {
                        let size = calc! {
                            length(filter(keep, xs)) == length(Bool::cases(yes, rest, keep(x)))
                                => Eq::lift(split);
                            _ == length(Bool::cases(yes, rest, false)) => Eq::lift(excluded);
                            _ == length(rest) => Eq::lift(Bool::cases_false(yes, rest));
                        };
                        calc! {
                            length(filter(keep, xs)) == length(rest) => size;
                            _ <= succ(length(tail)) => Nat::le_step(ih);
                            _ == length(xs) => Eq::symm(total);
                        }
                    }
                }
            }
        }
    }
}
```
<!-- /sample -->

This separates the computation of the filtered length from the
inequality. It works well if another conclusion uses `size`. Here
`size` is used exactly once and its endpoints appear twice.

## Follow the length all the way through

<!-- sample chain closed -->
[chain.rs](chain.rs) · **Replayed without search**

```rust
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
                let ih = filter_length_le(keep, tail);
                let rest = filter(keep, tail);
                let yes = cons(x, rest);
                let split = List::filter_cons(keep, x, tail);
                let total = List::length_cons(x, tail);

                match keep(x) {
                    #[given(included)]
                    true => {
                        calc! {
                            length(filter(keep, xs)) == length(Bool::cases(yes, rest, keep(x)))
                                => Eq::lift(split);
                            _ == length(Bool::cases(yes, rest, true)) => Eq::lift(included);
                            _ == length(yes) => Eq::lift(Bool::cases_true(yes, rest));
                            _ == succ(length(rest)) => List::length_cons(x, rest);
                            _ <= succ(length(tail)) => Nat::succ_le_succ(ih);
                            _ == length(xs) => Eq::symm(total);
                        }
                    }
                    #[given(excluded)]
                    false => {
                        calc! {
                            length(filter(keep, xs)) == length(Bool::cases(yes, rest, keep(x)))
                                => Eq::lift(split);
                            _ == length(Bool::cases(yes, rest, false)) => Eq::lift(excluded);
                            _ == length(rest) => Eq::lift(Bool::cases_false(yes, rest));
                            _ <= succ(length(tail)) => Nat::le_step(ih);
                            _ == length(xs) => Eq::symm(total);
                        }
                    }
                }
            }
        }
    }
}
```
<!-- /sample -->

For this example I would keep the continuous chain. In the inclusion
branch, both sides grow. In the exclusion branch only the upper bound
grows. Each branch has one inequality, next to the lemma explaining the
difference. The last equality turns that upper bound back into the
length of the original list. All other changes can be read as equalities.

The two shorter final lines in the first version result in fewer
individual checks. The complete chain still shows which application
of the induction hypothesis matters. Longer chains with several distinct
intermediate results could merit a named break.

## Change one reason, keep the same steps

<!-- sample hole search -->
[hole.rs](hole.rs) · **Replayed with explicit holes**

```rust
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
                let ih = filter_length_le(keep, tail);
                let rest = filter(keep, tail);
                let yes = cons(x, rest);
                let split = List::filter_cons(keep, x, tail);
                let total = List::length_cons(x, tail);

                match keep(x) {
                    #[given(included)]
                    true => {
                        calc! {
                            length(filter(keep, xs)) == length(Bool::cases(yes, rest, keep(x)))
                                => Eq::lift(split);
                            _ == length(Bool::cases(yes, rest, true)) => Eq::lift(included);
                            _ == length(yes) => Eq::lift(Bool::cases_true(yes, rest));
                            _ == succ(length(rest)) => List::length_cons(x, rest);
                            _ <= succ(length(tail)) => Nat::succ_le_succ(ih);
                            #[using(total)] _ == length(xs) => Eq::symm(auto());
                        }
                    }
                    #[given(excluded)]
                    false => {
                        calc! {
                            length(filter(keep, xs)) == length(Bool::cases(yes, rest, keep(x)))
                                => Eq::lift(split);
                            _ == length(Bool::cases(yes, rest, false)) => Eq::lift(excluded);
                            _ == length(rest) => Eq::lift(Bool::cases_false(yes, rest));
                            _ <= succ(length(tail)) => Nat::le_step(ih);
                            _ == length(xs) => Eq::symm(total);
                        }
                    }
                }
            }
        }
    }
}
```
<!-- /sample -->

Only the premise of the first symmetry is requested from the solver.
The chosen reversal stays fixed. The fact `total` is already available,
so the explicit reason in the preceding version is easier to follow.
The hole is a control for the automation boundary.

## Checks

All four files go through rustfmt, rustc staging and an independent
comparison with the same reference declaration. The first three replay
with search disabled. The last must fail without a receipt, then replay
with the single requested premise. The direct term, split chains and
continuous chain have 14, 22 and 18 mandatory roots respectively.
The two forms of endpoint transport expand to existing Alaya steps.
There is no transitivity instance inferred from the surrounding goal.

See [the implementation and limits](../../docs/transport.md) and
[the earlier comparison with shorter proof sketches](../filter_length_le/README.md).
