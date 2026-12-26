# Passing an argument about an arbitrary witness

An existential proof gives us an unspecified x satisfying r. To establish
t for the same x, pass a proof of r(x) → t(x) for every x to `map`.
The intermediate predicate is s. Each file declares the same helper
first and runs independently. We print the helper once.

## A two-step function

The inline form is short enough to scan, though the applications have
to be read from the inside out. The pair returned by the helper shows
why the witness stays the same.

<!-- sample inline closed -->
[inline.rs](inline.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod nesting {
    pub fn map<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        found: exists!(x: A, r(x)),
        step: fn(x: A, hx: proof!(r(x))) -> proof!(s(x)),
    ) -> exists!(x: A, s(x)) {
        let (a, ha) = found;
        (a, step(ha))
    }

    pub fn compose<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        t: fn(A) -> Prop,
        found: exists!(x: A, r(x)),
        first: fn(x: A, hx: proof!(r(x))) -> proof!(s(x)),
        second: fn(x: A, hx: proof!(s(x))) -> proof!(t(x)),
    ) -> exists!(x: A, t(x)) {
        map(found, |x, hx| second(first(hx)))
    }
}
```
<!-- /sample -->

## A short argument in reading order

I prefer this version for a single use. A reader can follow the two
premises from top to bottom. The name `hs` marks exactly where the
predicate changes, and the closure puts the scope of x on the page.

<!-- sample block closed -->
[block.rs](block.rs) · **Replayed without search**

```rust
pub fn compose<A>(
    r: fn(A) -> Prop,
    s: fn(A) -> Prop,
    t: fn(A) -> Prop,
    found: exists!(x: A, r(x)),
    first: fn(x: A, hx: proof!(r(x))) -> proof!(s(x)),
    second: fn(x: A, hx: proof!(s(x))) -> proof!(t(x)),
) -> exists!(x: A, t(x)) {
    map(found, |x, hx| {
        let hs = first(hx);
        second(hs)
    })
}
```
<!-- /sample -->

## A named function value

The type shows the whole transition at once. Here it shares a long line
with a repeated pair of binders and a nested application. I would use
a separate lemma if the transition deserved its own statement.

<!-- sample named closed -->
[named.rs](named.rs) · **Replayed without search**

```rust
pub fn compose<A>(
    r: fn(A) -> Prop,
    s: fn(A) -> Prop,
    t: fn(A) -> Prop,
    found: exists!(x: A, r(x)),
    first: fn(x: A, hx: proof!(r(x))) -> proof!(s(x)),
    second: fn(x: A, hx: proof!(s(x))) -> proof!(t(x)),
) -> exists!(x: A, t(x)) {
    let carry: fn(x: A, hx: proof!(r(x))) -> proof!(t(x)) = |x, hx| second(first(hx));
    map(found, carry)
}
```
<!-- /sample -->

## A local lemma

The signature is useful if we want to read or reuse the implication
independently. The reader has to look back at the enclosing definition
to see where the two premises come from. A local lemma in a staged proof
can refer to enclosing logical parameters.

<!-- sample lemma closed -->
[lemma.rs](lemma.rs) · **Replayed without search**

```rust
pub fn compose<A>(
    r: fn(A) -> Prop,
    s: fn(A) -> Prop,
    t: fn(A) -> Prop,
    found: exists!(x: A, r(x)),
    first: fn(x: A, hx: proof!(r(x))) -> proof!(s(x)),
    second: fn(x: A, hx: proof!(s(x))) -> proof!(t(x)),
) -> exists!(x: A, t(x)) {
    fn carry(x: A, hx: proof!(r(x))) -> proof!(t(x)) {
        let hs = first(hx);
        second(hs)
    }
    map(found, carry)
}
```
<!-- /sample -->

## One automation request

Only the proof of r(x) is open. The value x, both transformations and the
enclosing argument remain specified. I would keep `first(hx)` here. The
automated version is longer and hides a fact already in view.

<!-- sample hole search -->
[hole.rs](hole.rs) · **Replayed with explicit holes**

```rust
pub fn compose<A>(
    r: fn(A) -> Prop,
    s: fn(A) -> Prop,
    t: fn(A) -> Prop,
    found: exists!(x: A, r(x)),
    first: fn(x: A, hx: proof!(r(x))) -> proof!(s(x)),
    second: fn(x: A, hx: proof!(s(x))) -> proof!(t(x)),
) -> exists!(x: A, t(x)) {
    map(found, |x, hx| {
        let hs = first(x, auto());
        second(hs)
    })
}
```
<!-- /sample -->
