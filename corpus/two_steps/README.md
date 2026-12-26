# Two successive existential calls

A helper promises some greater integer. Use it twice to go strictly
beyond the successor of the initial integer. The proof must work for
every pair of results meeting the helper's contract. The helper happens
to return a successor, but the caller never assumes this.

## Write every argument

<!-- sample full closed -->
[full.rs](full.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod functions {
    pub fn two_steps(n: Int) -> exists!(b: Int, n + 1 < b) {
        fn greater(start: Int) -> exists!(a: Int, start < a) {
            (start + 1, Int::lt_add_one(start))
        }

        let (a, ha) = greater(n);
        let (b, hb) = greater(a);
        let first = Int::next_le_of_lt(n, a, ha);
        let bound = Int::lt_of_le_of_lt(n + 1, a, b, first, hb);
        (b, bound)
    }
}
```
<!-- /sample -->

The sequence is easy to follow. To read off the inequality that bridges
the two calls, we have to interpret both lemma names and their positions.

## Recover the mathematical parameters

<!-- sample named closed -->
[named.rs](named.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod functions {
    pub fn two_steps(n: Int) -> exists!(b: Int, n + 1 < b) {
        fn greater(start: Int) -> exists!(a: Int, start < a) {
            (start + 1, Int::lt_add_one(start))
        }

        let (a, ha) = greater(n);
        let (b, hb) = greater(a);
        let first = Int::next_le_of_lt(ha);
        let bound = Int::lt_of_le_of_lt(first, hb);
        (b, bound)
    }
}
```
<!-- /sample -->

This gives exactly the same emitted program and obligations. There is
no search for an intermediate integer or for evidence. The names
`first` and `bound` give us a place to intervene, but do little to
explain the use of discreteness.

## Inline both inferences

<!-- sample inline closed -->
[inline.rs](inline.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod functions {
    pub fn two_steps(n: Int) -> exists!(b: Int, n + 1 < b) {
        fn greater(start: Int) -> exists!(a: Int, start < a) {
            (start + 1, Int::lt_add_one(start))
        }

        let (a, ha) = greater(n);
        let (b, hb) = greater(a);
        (b, Int::lt_of_le_of_lt(Int::next_le_of_lt(ha), hb))
    }
}
```
<!-- /sample -->

This is economical once one knows the library. It buries the transition
from strict order to a lower bound on the successor.

## Give the lower bound a local proof

<!-- sample bound closed -->
[bound.rs](bound.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod functions {
    pub fn two_steps(n: Int) -> exists!(b: Int, n + 1 < b) {
        fn greater(start: Int) -> exists!(a: Int, start < a) {
            (start + 1, Int::lt_add_one(start))
        }

        let (a, ha) = greater(n);
        let (b, hb) = greater(a);
        let bound: proof!(n + 1 < b) = {
            let first: proof!(n + 1 <= a) = Int::next_le_of_lt(ha);
            Int::lt_of_le_of_lt(first, hb)
        };
        (b, bound)
    }
}
```
<!-- /sample -->

We can stop at `n + 1 < b`, or read the block
to find the key intermediate statement `n + 1 <= a` directly. The
scope of `first` ends there. Neither use of `greater` needs to change
if that local argument is replaced.

## Keep the change of relation in view

<!-- sample rows closed -->
[rows.rs](rows.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod functions {
    pub fn two_steps(n: Int) -> exists!(b: Int, n + 1 < b) {
        fn greater(start: Int) -> exists!(a: Int, start < a) {
            (start + 1, Int::lt_add_one(start))
        }

        let (a, ha) = greater(n);
        let (b, hb) = greater(a);
        let bound = calc! {
            n + 1 <= a => Int::next_le_of_lt(ha);
            _ < b => hb;
        };
        (b, bound)
    }
}
```
<!-- /sample -->

Of these five complete arguments I now prefer the two rows. The first
line shows exactly what we learn from discreteness. The second attaches
`hb` to the strict edge. The intermediate a remains the same even though
the relation changes. In return we depend on a reader recognizing that
a weak bound followed by a strict one is strict. If that composition
were the point of the exercise, I would keep the named rule in the
preceding block. Both forms use the same registered theorem.

## Keep the application and open its last argument

<!-- sample hole search -->
[hole.rs](hole.rs) · **Replayed with explicit holes**

```rust
#[svr_proof::module]
pub mod functions {
    pub fn two_steps(n: Int) -> exists!(b: Int, n + 1 < b) {
        fn greater(start: Int) -> exists!(a: Int, start < a) {
            (start + 1, Int::lt_add_one(start))
        }

        let (a, ha) = greater(n);
        let (b, hb) = greater(a);
        let first = Int::next_le_of_lt(ha);
        (b, Int::lt_of_le_of_lt(first, auto()))
    }
}
```
<!-- /sample -->

Compare the inlined proof with its inner inference named. The final
witness fixes the right endpoint and `first` fixes the middle term.
Only `a < b` goes to search. Writing `hb` would be clearer and shorter.
