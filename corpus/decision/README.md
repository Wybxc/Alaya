# Which step needs the case split?

Filtering a nonempty list gives either the filtered tail or that tail
with one element in front. Both fit in the length of the original tail
plus one. The whole calculation has three steps.

```rust
calc! {
    length(filter(keep, xs)) == length(selected) => Eq::lift(List::filter_cons());
    _ <= succ(length(tail)) => bound;
    _ == length(xs) => Eq::symm(List::length_cons());
}
```

Only the middle line depends on the choice. The [earlier layout](../transport/chain.rs)
duplicates the first and final steps in each branch. Compare the next
three proofs with **all** of the value arguments to the computation
lemmas written out. Then compare the final two, first removing redundant
arguments and finally asking the solver for one equality.

## Put the match on the line that needs it

The claim sits immediately above the two cases. Inside the long outer
macro rustfmt leaves much of the layout to the author. Reading from the
first line to the last requires skipping two inner calculations. I would
use this form if each branch had a short reason.

<!-- sample row closed -->
[row.rs](row.rs) · **Replayed without search**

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
                let rest = filter(keep, tail);
                let with_x = cons(x, rest);
                let selected = Bool::cases(with_x, rest, keep(x));
                let ih = filter_length_le(keep, tail);

                calc! {
                    length(filter(keep, xs)) == length(selected)
                        => Eq::lift(List::filter_cons(keep, x, tail));
                    _ <= succ(length(tail)) => match keep(x) {
                        #[given(included)]
                        true => calc! {
                            length(selected) == length(Bool::cases(with_x, rest, true))
                                => Eq::lift(included);
                            _ == length(with_x) => Eq::lift(Bool::cases_true(with_x, rest));
                            _ == succ(length(rest)) => List::length_cons(x, rest);
                            _ <= succ(length(tail)) => Nat::succ_le_succ(ih);
                        },
                        #[given(excluded)]
                        false => calc! {
                            length(selected) == length(Bool::cases(with_x, rest, false))
                                => Eq::lift(excluded);
                            _ == length(rest) => Eq::lift(Bool::cases_false(with_x, rest));
                            _ <= succ(length(tail)) => Nat::le_step(ih);
                        },
                    };
                    _ == length(xs) => Eq::symm(List::length_cons(x, tail));
                }
            }
        }
    }
}
```
<!-- /sample -->

## Give the selected list its bound first

This is my preferred structure here. The typed binding states a useful
intermediate claim even for a reader who skips the calculations. If the
head stays, both lengths increase by one. Otherwise only the upper bound
increases. The same induction hypothesis appears at the two places where
this distinction matters.

<!-- sample bound closed -->
[bound.rs](bound.rs) · **Replayed without search**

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
                let rest = filter(keep, tail);
                let with_x = cons(x, rest);
                let selected = Bool::cases(with_x, rest, keep(x));
                let ih = filter_length_le(keep, tail);

                let bound: proof!(length(selected) <= succ(length(tail))) = match keep(x) {
                    #[given(included)]
                    true => calc! {
                        length(selected) == length(Bool::cases(with_x, rest, true))
                            => Eq::lift(included);
                        _ == length(with_x) => Eq::lift(Bool::cases_true(with_x, rest));
                        _ == succ(length(rest)) => List::length_cons(x, rest);
                        _ <= succ(length(tail)) => Nat::succ_le_succ(ih);
                    },
                    #[given(excluded)]
                    false => calc! {
                        length(selected) == length(Bool::cases(with_x, rest, false))
                            => Eq::lift(excluded);
                        _ == length(rest) => Eq::lift(Bool::cases_false(with_x, rest));
                        _ <= succ(length(tail)) => Nat::le_step(ih);
                    },
                };
                calc! {
                    length(filter(keep, xs)) == length(selected)
                        => Eq::lift(List::filter_cons(keep, x, tail));
                    _ <= succ(length(tail)) => bound;
                    _ == length(xs) => Eq::symm(List::length_cons(x, tail));
                }
            }
        }
    }
}
```
<!-- /sample -->

## Extract the argument for any test

The helper states a slightly more general fact. It works for either
Boolean, regardless of where that value comes from. The proof still
uses the tail, the head and the surrounding induction hypothesis.
Here it is called once. The extra parameter and the second name for
the possible output seem useful only if that generality matters later.

<!-- sample lemma closed -->
[lemma.rs](lemma.rs) · **Replayed without search**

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
```
<!-- /sample -->

## Keep the bound and recover seven argument lists

Every computation rule is still named. The preceding expressions
identify the arguments of each rule, including the two branches of
`Bool::cases`. The changed element and tail stay visible in the
induction and the definition of `with_x`. I prefer this version for
the computation rows. I would keep the arguments to the recursive call
even if the surrounding goal suggested them.

<!-- sample inferred closed -->
[inferred.rs](inferred.rs) · **Replayed without search**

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
                length(filter(keep, xs)) == length(xs) => Eq::lift(List::filter_nil());
                _ <= length(xs) => Nat::le_refl();
            },
            Cons(x, tail) => {
                let rest = filter(keep, tail);
                let with_x = cons(x, rest);
                let selected = Bool::cases(with_x, rest, keep(x));
                let ih = filter_length_le(keep, tail);

                let bound: proof!(length(selected) <= succ(length(tail))) = match keep(x) {
                    #[given(included)]
                    true => calc! {
                        length(selected) == length(Bool::cases(with_x, rest, true))
                            => Eq::lift(included);
                        _ == length(with_x) => Eq::lift(Bool::cases_true());
                        _ == succ(length(rest)) => List::length_cons();
                        _ <= succ(length(tail)) => Nat::succ_le_succ(ih);
                    },
                    #[given(excluded)]
                    false => calc! {
                        length(selected) == length(Bool::cases(with_x, rest, false))
                            => Eq::lift(excluded);
                        _ == length(rest) => Eq::lift(Bool::cases_false());
                        _ <= succ(length(tail)) => Nat::le_step(ih);
                    },
                };
                calc! {
                    length(filter(keep, xs)) == length(selected)
                        => Eq::lift(List::filter_cons());
                    _ <= succ(length(tail)) => bound;
                    _ == length(xs) => Eq::symm(List::length_cons());
                }
            }
        }
    }
}
```
<!-- /sample -->

## Open just the equality used backwards

Keeping `Eq::symm` shows the direction of the last step. The reader can
still see the induction in both branches, but has to infer which list
equation closes the calculation. Here the name `List::length_cons` is
short enough that I would keep it.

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
                length(filter(keep, xs)) == length(xs) => Eq::lift(List::filter_nil());
                _ <= length(xs) => Nat::le_refl();
            },
            Cons(x, tail) => {
                let rest = filter(keep, tail);
                let with_x = cons(x, rest);
                let selected = Bool::cases(with_x, rest, keep(x));
                let ih = filter_length_le(keep, tail);

                let bound: proof!(length(selected) <= succ(length(tail))) = match keep(x) {
                    #[given(included)]
                    true => calc! {
                        length(selected) == length(Bool::cases(with_x, rest, true))
                            => Eq::lift(included);
                        _ == length(with_x) => Eq::lift(Bool::cases_true());
                        _ == succ(length(rest)) => List::length_cons();
                        _ <= succ(length(tail)) => Nat::succ_le_succ(ih);
                    },
                    #[given(excluded)]
                    false => calc! {
                        length(selected) == length(Bool::cases(with_x, rest, false))
                            => Eq::lift(excluded);
                        _ == length(rest) => Eq::lift(Bool::cases_false());
                        _ <= succ(length(tail)) => Nat::le_step(ih);
                    },
                };
                calc! {
                    length(filter(keep, xs)) == length(selected)
                        => Eq::lift(List::filter_cons());
                    _ <= succ(length(tail)) => bound;
                    _ == length(xs) => Eq::symm(auto());
                }
            }
        }
    }
}
```
<!-- /sample -->

## What was checked

All five versions are checked in isolation against the same public
declaration, using the same library facts and the same induction
principle. The [controls](../../scripts/decision.py) check visibility of
the two branch facts, completeness of the split, orientation, permissions
and the exact target of the one open request. The full and shorter
argument lists produce byte-identical job files. Individual terms in
the lowered author expressions do differ, because a recovered argument
can expand a local abbreviation. The [Lean comparison](../../DecisionBook.lean)
relates the source accounts of the two checked books.

Run `lake env python3 scripts/styles.py decision` after the
[corpus prerequisites](../README.md).
