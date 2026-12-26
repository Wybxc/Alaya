# Returning an abstract witness

The only input that mentions an inhabitant of `A` is a proof of
existence. The result has exactly that existential type. There is no
given `A` term, constructor or choice operation.

## Return the whole package

<!-- sample whole closed -->
[whole.rs](whole.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod functions {
    pub fn unpack<A>(r: fn(A) -> Prop, found: exists!(a: A, r(a))) -> exists!(a: A, r(a)) {
        found
    }
}
```
<!-- /sample -->

I prefer this for an unchanged postcondition. A reader can compare the
two types directly. This uses a logical result, with no Rust value that
can be inspected at runtime.

## Open and reassemble

<!-- sample repack closed -->
[repack.rs](repack.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod functions {
    pub fn unpack<A>(r: fn(A) -> Prop, found: exists!(a: A, r(a))) -> exists!(a: A, r(a)) {
        let (a, ha) = found;
        (a, ha)
    }
}
```
<!-- /sample -->

The pair pattern shows the local name for an arbitrary witness and the
separate name for the evidence about it. The result closes the scope by
packaging them together. Use this form when something changes, as in
[map](../map/README.md).

## Spell the eliminator out

<!-- sample explicit closed -->
[explicit.rs](explicit.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod functions {
    pub fn unpack<A>(r: fn(A) -> Prop, found: exists!(a: A, r(a))) -> exists!(a: A, r(a)) {
        Exists::elim(
            found,
            forall(|x: A| imply(r(x), |hx| Exists::intro(Exists(|y: A| r(y)), x, hx))),
            Exists(|a: A| r(a)),
        )
    }
}
```
<!-- /sample -->

Compare the previous pattern with the two binders of the continuation.
The result proposition is written outside both binders. It cannot name
the fresh witness. The repetition shows the scoping rule, but is
distracting when the goal is simply to pass the package on.

## Keep the witness and leave a proof hole

<!-- sample hole search -->
[hole.rs](hole.rs) · **Replayed with explicit holes**

```rust
#[svr_proof::module]
pub mod functions {
    pub fn unpack<A>(r: fn(A) -> Prop, found: exists!(a: A, r(a))) -> exists!(a: A, r(a)) {
        let (a, ha) = found;
        (a, auto())
    }
}
```
<!-- /sample -->

Only the evidence that the chosen witness satisfies the predicate is
missing. This is a poor trade here. The fact was named on the preceding
line. No search for a witness takes place.
