# Transitivity of equality

Given `a == b` and `b == c`, prove `a == c`. The profile excludes the
registered theorem `Eq.trans`, whose statement is the very claim under
test. Alaya's primitive equality inferences remain available. In
particular the expression `Eq::trans(ab, bc)` constructs a transitivity
inference. All successful versions cite zero library theorems.

## Follow the premises

<!-- sample term closed -->
[term.rs](term.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod functions {
    pub fn trans<A>(a: A, b: A, c: A, ab: proof!(a == b), bc: proof!(b == c)) -> proof!(a == c) {
        Eq::trans(ab, bc)
    }
}
```
<!-- /sample -->

This is the version I would keep. The premises already give the
intermediate term and the order. Naming another fact would add no
mathematical information.

## Reverse the path

<!-- sample flip closed -->
[flip.rs](flip.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod functions {
    pub fn trans<A>(a: A, b: A, c: A, ab: proof!(a == b), bc: proof!(b == c)) -> proof!(a == c) {
        Eq::symm(Eq::trans(Eq::symm(bc), Eq::symm(ab)))
    }
}
```
<!-- /sample -->

Here the evidence is just as explicit, but the first premise one reads
now comes second in the signature. The three direction changes add work
for the reader even when each step is elementary.

## Replace equals in a predicate

<!-- sample transport closed -->
[transport.rs](transport.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod functions {
    pub fn trans<A>(a: A, b: A, c: A, ab: proof!(a == b), bc: proof!(b == c)) -> proof!(a == c) {
        transport(Eq::congr(Eq::refl(Eq::<A>(a)), Eq::symm(bc)), ab)
    }
}
```
<!-- /sample -->

This version explains a different mathematical idea. Regard equality to
`a` as a predicate and change its argument along `bc`. The backwards
equality comes from transport's target-first convention. I would use it
to teach substitution, where the predicate is the point of the example.

## Request just the second premise

<!-- sample hole search -->
[hole.rs](hole.rs) · **Replayed with explicit holes**

```rust
#[svr_proof::module]
pub mod functions {
    pub fn trans<A>(a: A, b: A, c: A, ab: proof!(a == b), bc: proof!(b == c)) -> proof!(a == c) {
        Eq::trans(ab, auto())
    }
}
```
<!-- /sample -->

Compare the first version directly. The search request saves almost
nothing and hides the source of one of the two premises. The expected
statement of the missing step is fixed by `ab` and the result.

## A tempting calculation that fails the dependency control

<!-- sample rows rejected -->
[rows.rs](rows.rs) · **Compiled and lowered, rejected by the planner**

```rust
#[svr_proof::module]
pub mod functions {
    pub fn trans<A>(a: A, b: A, c: A, ab: proof!(a == b), bc: proof!(b == c)) -> proof!(a == c) {
        calc! {
            a == b => ab;
            _ == c => bc;
        }
    }
}
```
<!-- /sample -->

A calculation joins rows using the verifier's registered composition
rule. This particular profile removes that rule. The test demands the
specific missing-composition diagnostic from both planning and replay.
Adding the goal as an authorized lemma to make these two lines work
would defeat this exercise. For valid examples with a different target
see [append associativity](../append_assoc/README.md).
