# Reversing twice

**Read for the reason reversal works.** In the cons case the first
reverse moves x to the end. Reversing the resulting append puts x at
the front again. Induction then restores the tail.

Every file contains the same independent proofs of append associativity
and reversal of an append. The helper bodies are printed once. Each
subsequent excerpt shows the entire replacement function. The header
`decreases(xs)` fixes the inductive argument.

## Name just the two ingredients

<!-- sample calls search -->
[calls.rs](calls.rs) · **Replayed with explicit holes**

```rust
#[svr_proof::module]
pub mod fundamentals {
    #[decreases(xs)]
    pub fn append_assoc<A>(
        xs: List<A>,
        ys: List<A>,
        zs: List<A>,
    ) -> Proof<{ append(append(xs, ys), zs) == append(xs, append(ys, zs)) }> {
        match xs {
            Nil => auto(),
            Cons(_, tail) => {
                let ih = append_assoc(tail, ys, zs);
                auto()
            }
        }
    }

    #[decreases(xs)]
    fn reverse_append<A>(
        xs: List<A>,
        ys: List<A>,
    ) -> Proof<{ reverse(append(xs, ys)) == append(reverse(ys), reverse(xs)) }> {
        match xs {
            Nil => auto(),
            Cons(x, tail) => {
                let ih = reverse_append(tail, ys);
                let regroup = append_assoc(reverse(ys), reverse(tail), cons(x, nil()));
                auto()
            }
        }
    }

    #[decreases(xs)]
    pub fn reverse_reverse<A>(xs: List<A>) -> Proof<{ reverse(reverse(xs)) == xs }> {
        match xs {
            Nil => auto(),
            Cons(x, tail) => {
                let split = reverse_append(reverse(tail), cons(x, nil()));
                let ih = reverse_reverse(tail);
                auto()
            }
        }
    }
}
```
<!-- /sample -->

This is a good compact call graph. It tells us which lemma matters and
where induction applies. Its last line leaves the reader to reconstruct
how the equations line up.

## State the change of order

<!-- sample named search -->
[named.rs](named.rs) · **Replayed with explicit holes**

```rust
#[decreases(xs)]
pub fn reverse_reverse<A>(xs: List<A>) -> Proof<{ reverse(reverse(xs)) == xs }> {
    match xs {
        Nil => auto(),
        Cons(x, tail) => {
            let one = cons(x, nil());
            let split: Proof<
                {
                    reverse(append(reverse(tail), one))
                        == append(reverse(one), reverse(reverse(tail)))
                },
            > = reverse_append(reverse(tail), one);
            let ih = reverse_reverse(tail);
            auto()
        }
    }
}
```
<!-- /sample -->

Now the reversal of a concatenation can be read directly. The cost is
easy to see in rustfmt's treatment of the long braced type argument.
The proposition and its reason end up far apart.

## Put the change in a local proof

<!-- sample local search -->
[local.rs](local.rs) · **Replayed with explicit holes**

```rust
#[decreases(xs)]
pub fn reverse_reverse<A>(xs: List<A>) -> Proof<{ reverse(reverse(xs)) == xs }> {
    match xs {
        Nil => auto(),
        Cons(x, tail) => {
            let one = cons(x, nil());
            let ih = reverse_reverse(tail);
            let finish: Proof<{ reverse(append(reverse(tail), one)) == cons(x, tail) }> = {
                let split = reverse_append(reverse(tail), one);
                auto()
            };
            auto()
        }
    }
}
```
<!-- /sample -->

The type of finish says why a second reverse helps. The body keeps split
private. Use this when the argument about that append grows. In this
small example the two solver requests hide which reductions occur.

## Trace the transformations

<!-- sample rows search -->
[rows.rs](rows.rs) · **Replayed with explicit holes**

```rust
#[decreases(xs)]
pub fn reverse_reverse<A>(xs: List<A>) -> Proof<{ reverse(reverse(xs)) == xs }> {
    match xs {
        Nil => auto(),
        Cons(x, tail) => {
            let one = cons(x, nil());
            let ih = reverse_reverse(tail);
            calc! {
                reverse(reverse(xs)) == reverse(append(reverse(tail), one)) => auto();
                reverse(append(reverse(tail), one)) == append(reverse(one), reverse(reverse(tail)))
                    => reverse_append(reverse(tail), one);
                append(reverse(one), reverse(reverse(tail))) == cons(x, tail) => auto();
            }
        }
    }
}
```
<!-- /sample -->

This is the first version that lets me read the first reversal, the
swapped append and the restored list without mentally evaluating a
goal. The middle line is also where repeating the preceding right side
starts costing a whole extra line.

## Keep the previous endpoint

<!-- sample carry search -->
[carry.rs](carry.rs) · **Replayed with explicit holes**

```rust
#[decreases(xs)]
pub fn reverse_reverse<A>(xs: List<A>) -> Proof<{ reverse(reverse(xs)) == xs }> {
    match xs {
        Nil => auto(),
        Cons(x, tail) => {
            let one = cons(x, nil());
            let ih = reverse_reverse(tail);
            calc! {
                reverse(reverse(xs)) == reverse(append(reverse(tail), one)) => auto();
                _ == append(reverse(one), reverse(reverse(tail)))
                    => reverse_append(reverse(tail), one);
                _ == cons(x, tail) => auto();
            }
        }
    }
}
```
<!-- /sample -->

This is the variant I would use first. The sequence of right sides reads
top to bottom, and the nontrivial lemma sits at the change of order.
The carried term is a deterministic copy. The two calls to auto ask for
proofs. An explicit left side should remain available when a reader needs
a standalone assertion. Here the two calculation layouts lower to identical programs,
including row sites. The shared helpers still contain four explicit holes.

## How far can we refine the proof?

[The fully explicit Rust version](../../crates/examples/src/structural.rs)
closes all three functions with no holes, including the two helpers.
Its [installed statements](../../StructuralBook.lean) use the same list
operators. The Cons case gives a separate name to the singleton reversal.
The main chain still has the same pivot, the step using reverse_append.
The nested congruence terms explain exactly which occurrence is changed
but obscure that pivot when read continuously. I would use the short
chain above for review, and expand a row locally when debugging.
There is also a [closed version with compact congruence steps](../congruence/README.md)
that keeps both the singleton proof and the induction hypothesis visible.
