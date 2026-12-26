# Mapping an existential package

**Read for the witness.** We know that some element of an abstract A
satisfies r. The caller supplies a proof that any such element satisfies
s. Reuse that same element. There is no inhabitant of A in the signature
and no function for choosing one.

## Same evidence, different presentation

### Give the new fact a name

<!-- sample named closed -->
[named.rs](named.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod functions {
    pub fn map<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        found: Exists<{ |a: A| r(a) }>,
        step: fn(x: A, hx: Proof<{ r(x) }>) -> Proof<{ s(x) }>,
    ) -> Exists<{ |a: A| s(a) }> {
        let (a, ha) = found;
        let hs = step(a, ha);
        (a, hs)
    }
}
```
<!-- /sample -->

The pair pattern distinguishes an arbitrary element from evidence about
it. The last line shows which element we keep. The signature is accurate,
but the reader has to skip three layers of delimiters to find each predicate.

### Return the transformed package directly

<!-- sample direct closed -->
[direct.rs](direct.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod functions {
    pub fn map<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        found: Exists<{ |a: A| r(a) }>,
        step: fn(x: A, hx: Proof<{ r(x) }>) -> Proof<{ s(x) }>,
    ) -> Exists<{ |a: A| s(a) }> {
        let (a, ha) = found;
        (a, step(a, ha))
    }
}
```
<!-- /sample -->

Both proofs make the application explicit. Here the reader can compare
`(a, ha)` with the new pair almost immediately. I would use this for a
single use, and keep the name when the fact is reused or needs a local proof.

### Mark roles in type position

<!-- sample roles draft -->
[roles.rs](roles.rs) · **Layout draft, rustfmt only**

```rust
#[svr_proof::module]
pub mod functions {
    pub fn map<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        found: exists!(a: A, r(a)),
        step: fn(x: A, hx: proof!(r(x))) -> proof!(s(x)),
    ) -> exists!(a: A, s(a)) {
        let (a, ha) = found;
        let hs = step(a, ha);
        (a, hs)
    }
}
```
<!-- /sample -->

I prefer this signature for the experiment. The mathematical inputs and
evidence inputs stay in call order. The typed existential binder is short,
and the scope of a is the predicate inside its parentheses. The cost is
a macro in a type position unfamiliar to some Rust readers. The body is
identical to the named version so the tradeoff is easy to isolate.

### Move evidence to the margin

<!-- sample attributes draft -->
[attributes.rs](attributes.rs) · **Layout draft, rustfmt only**

```rust
#[svr_proof::module]
pub mod functions {
    #[given(found: exists!(a: A, r(a)))]
    #[given(step: fn(x: A, hx: proof!(r(x))) -> proof!(s(x)))]
    #[prove(exists!(a: A, s(a)))]
    pub fn map<A>(r: fn(A) -> Prop, s: fn(A) -> Prop) {
        let (a, ha) = found;
        let hs = step(a, ha);
        (a, hs)
    }
}
```
<!-- /sample -->

This draft treats the attributes as real trailing parameters and a real
logical return, in source order. A call would still be
`map(r, s, found, step)`. Nothing would be looked up implicitly. The two
extra arguments are hard to count from the function line. They also
refer forward to A, r and s. I would leave this layout out for now.

## Same presentation, less evidence

<!-- sample hole search -->
[hole.rs](hole.rs) · **Replayed with explicit holes**

```rust
#[svr_proof::module]
pub mod functions {
    pub fn map<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        found: Exists<{ |a: A| r(a) }>,
        step: fn(x: A, hx: Proof<{ r(x) }>) -> Proof<{ s(x) }>,
    ) -> Exists<{ |a: A| s(a) }> {
        let (a, ha) = found;
        let hs = step(a, auto());
        (a, hs)
    }
}
```
<!-- /sample -->

The only hole is the proof of r(a). The earlier version names ha in
exactly that position. Asking for search saves no reading effort here
and obscures how the arbitrary element meets the premise of step.
