# Filtering cannot increase length

Induct on the input list and split on the Boolean predicate at its
head. The two arithmetic steps differ. Keeping the element increases
both lengths, dropping it increases only the input length.

## Show the two changes

<!-- sample change search -->
[change.rs](change.rs) · **Replayed with explicit holes**

```rust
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
```
<!-- /sample -->

The names tell us what happens. A reader unfamiliar with `Nat::le_step`
has to reconstruct the second inequality from the name.

## Supply all mathematical arguments

<!-- sample values search -->
[values.rs](values.rs) · **Replayed with explicit holes**

```rust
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
                let kept = length(filter(keep, tail));
                let total = length(tail);
                match keep(x) {
                    true => {
                        let both_grow = Nat::succ_le_succ(kept, total, ih);
                        auto()
                    }
                    false => {
                        let only_input_grows = Nat::le_step(kept, total, ih);
                        auto()
                    }
                }
            }
        }
    }
}
```
<!-- /sample -->

Here the reader can see which two lengths are compared, but must still
look up which side changes. The two lemmas and their evidence are
unchanged.

## Put the inequalities in the source

<!-- sample bounds search -->
[bounds.rs](bounds.rs) · **Replayed with explicit holes**

```rust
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
                let kept = length(filter(keep, tail));
                let total = length(tail);
                match keep(x) {
                    true => {
                        let both_grow: proof!(succ(kept) <= succ(total)) = Nat::succ_le_succ(ih);
                        auto()
                    }
                    false => {
                        let only_input_grows: proof!(kept <= succ(total)) = Nat::le_step(ih);
                        auto()
                    }
                }
            }
        }
    }
}
```
<!-- /sample -->

I prefer this rendition. Giving the lengths short names pays for itself
twice. Each inequality explains its branch without requiring a reader
to know the cited lemma. Hiding the last step has a cost. The solver
still has to expose the chosen branch of filter. For the three versions
above the two local assertions have identical judgments, permissions and
assigned derivations after removing source locations and job names.

## Account for each computation

<!-- sample complete closed -->
[complete.rs](complete.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod induction {
    #[decreases(xs)]
    pub fn filter_length_le<A>(
        keep: fn(A) -> Bool,
        xs: List<A>,
    ) -> proof!(length(filter(keep, xs)) <= length(xs)) {
        match xs {
            Nil => transport(
                Eq::congr(
                    Eq::congr(
                        Eq::refl(Nat::le),
                        Eq::congr(Eq::refl(length::<A>), List::filter_nil(keep)),
                    ),
                    Eq::refl(length(xs)),
                ),
                Nat::le_refl(length(xs)),
            ),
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
                                => Eq::congr(Eq::refl(length::<A>), split);
                            _ == length(Bool::cases(yes, rest, true))
                                => Eq::congr(Eq::refl(length::<A>), Eq::congr(Eq::refl(Bool::cases(yes, rest)), included));
                            _ == length(yes) => Eq::congr(Eq::refl(length::<A>), Bool::cases_true(yes, rest));
                            _ == succ(length(rest)) => List::length_cons(x, rest);
                        };
                        transport(
                            Eq::congr(Eq::congr(Eq::refl(Nat::le), size), total),
                            Nat::succ_le_succ(ih),
                        )
                    }
                    #[given(excluded)]
                    false => {
                        let size = calc! {
                            length(filter(keep, xs)) == length(Bool::cases(yes, rest, keep(x)))
                                => Eq::congr(Eq::refl(length::<A>), split);
                            _ == length(Bool::cases(yes, rest, false))
                                => Eq::congr(Eq::refl(length::<A>), Eq::congr(Eq::refl(Bool::cases(yes, rest)), excluded));
                            _ == length(rest) => Eq::congr(Eq::refl(length::<A>), Bool::cases_false(yes, rest));
                        };
                        transport(
                            Eq::congr(Eq::congr(Eq::refl(Nat::le), size), total),
                            Nat::le_step(ih),
                        )
                    }
                }
            }
        }
    }
}
```
<!-- /sample -->

Read `included` as the proof that the test equals true inside this arm.
The other branch has a different local fact. The two size calculations
document the link between the recursive filter and the arithmetic.
The repeated lifts through `length` and `Nat::le` make the two distinct
bounds harder to spot. This version is a useful reference for turning
off search.
