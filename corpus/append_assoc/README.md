# Associativity of append

Induct on the first list, keeping both other lists fixed. The only use
of the induction hypothesis is under the constructor that restores the
head. The verifier has no rule for append associativity. Each file
defines the same polymorphic theorem in isolation.

## Just the induction

<!-- sample spine search -->
[spine.rs](spine.rs) · **Replayed with explicit holes**

```rust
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
```
<!-- /sample -->

This shows exactly what decreases. To find out why the smaller
equality is sufficient, the reader has to know how append computes.

## State what the head preserves

<!-- sample named search -->
[named.rs](named.rs) · **Replayed with explicit holes**

```rust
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
```
<!-- /sample -->

The typed binding makes congruence visible. The statement repeats the
longest two subterms, and still leaves the connection to the initial
goal implicit. The two variants above have the same two holes. Naming
`attach` additionally makes the congruence a mandatory checked step.
A later solver is free to find another route.

## Put the change between two computations

<!-- sample rows search -->
[rows.rs](rows.rs) · **Replayed with explicit holes**

```rust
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
                calc! {
                    append(append(xs, ys), zs) == cons(x, append(append(tail, ys), zs)) => auto();
                    _ == cons(x, append(tail, append(ys, zs))) => Eq::congr(Eq::refl(cons(x)), ih);
                    _ == append(xs, append(ys, zs)) => auto();
                }
            }
        }
    }
}
```
<!-- /sample -->

This is the version I would give to a reader learning structural proofs.
Following the left-hand side into the first row explains where the head
comes from. The third row explains where it goes. A reader can focus on
the middle change without expanding either computation.

## Expose the computations too

<!-- sample complete closed -->
[complete.rs](complete.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod structural {
    #[decreases(xs)]
    pub fn append_assoc<A>(
        xs: List<A>,
        ys: List<A>,
        zs: List<A>,
    ) -> proof!(append(append(xs, ys), zs) == append(xs, append(ys, zs))) {
        match xs {
            Nil => calc! {
                append(append(xs, ys), zs) == append(ys, zs)
                    => Eq::congr(Eq::congr(Eq::refl(append::<A>), List::nil_append(ys)), Eq::refl(zs));
                _ == append(xs, append(ys, zs)) => Eq::symm(List::nil_append(append(ys, zs)));
            },
            Cons(x, tail) => {
                let ih = append_assoc(tail, ys, zs);
                calc! {
                    append(append(xs, ys), zs) == append(cons(x, append(tail, ys)), zs)
                        => Eq::congr(Eq::congr(Eq::refl(append::<A>), List::cons_append(x, tail, ys)), Eq::refl(zs));
                    _ == cons(x, append(append(tail, ys), zs)) => List::cons_append(x, append(tail, ys), zs);
                    _ == cons(x, append(tail, append(ys, zs))) => Eq::congr(Eq::refl(cons(x)), ih);
                    _ == append(xs, append(ys, zs)) => Eq::symm(List::cons_append(x, tail, append(ys, zs)));
                }
            }
        }
    }
}
```
<!-- /sample -->

Here the first computation requires two rewrites, so the chain has an
extra row. The price of fine control is visible in the nested congruence
over a binary function. Use this version when the reduction rules
themselves matter. The two calculations differ in decomposition as
well as in guidance.
