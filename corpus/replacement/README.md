# What should change when a reader expands one reason?

The witness must remain the same while two implications transform its
predicate. These are three standalone clients of the same assumptions.
The named statement and its permission list stay fixed. The public
formula is also checked against [compose](../compose/README.md) with
only the module name changed. There is no helper in scope here.

## Read inside out

<!-- sample inline closed -->
[inline.rs](inline.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod replacement {
    #[using(found, first, second)]
    pub fn compose<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        t: fn(A) -> Prop,
        found: exists!(x: A, r(x)),
        first: fn(x: A, h: proof!(r(x))) -> proof!(s(x)),
        second: fn(x: A, h: proof!(s(x))) -> proof!(t(x)),
    ) -> exists!(x: A, t(x)) {
        let (a, ha) = found;
        let ht: proof!(t(a)) = {
            // Both implications apply to the same witness.
            second(first(ha))
        };
        (a, ht)
    }
}
```
<!-- /sample -->

This is enough when both arrows are in view and no other step uses
the intermediate result. Reading the call from the inside out takes
one glance back at the types of `first` and `second`.

## Name the middle proposition

<!-- sample named closed -->
[named.rs](named.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod replacement {
    #[using(found, first, second)]
    pub fn compose<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        t: fn(A) -> Prop,
        found: exists!(x: A, r(x)),
        first: fn(x: A, h: proof!(r(x))) -> proof!(s(x)),
        second: fn(x: A, h: proof!(s(x))) -> proof!(t(x)),
    ) -> exists!(x: A, t(x)) {
        let (a, ha) = found;
        let ht: proof!(t(a)) = {
            let hs: proof!(s(a)) = first(ha);
            second(hs)
        };
        (a, ht)
    }
}
```
<!-- /sample -->

Here the local claim `s(a)` spells out which predicate holds of which
witness. The signatures alone allow a reader to reconstruct it, but with
a longer argument I would prefer this version. The name `hs` is useful
only while building `ht`. It cannot be read at the final pair.

## Keep the statement and ask for one premise

<!-- sample hole search -->
[hole.rs](hole.rs) · **Replayed with explicit holes**

```rust
#[svr_proof::module]
pub mod replacement {
    #[using(found, first, second)]
    pub fn compose<A>(
        r: fn(A) -> Prop,
        s: fn(A) -> Prop,
        t: fn(A) -> Prop,
        found: exists!(x: A, r(x)),
        first: fn(x: A, h: proof!(r(x))) -> proof!(s(x)),
        second: fn(x: A, h: proof!(s(x))) -> proof!(t(x)),
    ) -> exists!(x: A, t(x)) {
        let (a, ha) = found;
        let ht: proof!(t(a)) = {
            let hs: proof!(s(a)) = first(auto());
            second(hs)
        };
        (a, ht)
    }
}
```
<!-- /sample -->

The last edit asks for evidence of `r(a)` at a precise point. The witness
is fixed by the expected `s(a)`. The two implication applications remain
explicit. I would keep `ha` here. It is shorter and identifies what the
first implication consumes.

## Check the edit

The first two files use the same locations for the package, consumer
and return. This lets the test compare them without normalizing a single
name, span, permission, hypothesis or evidence step. The comment in the
first version makes the shared witness explicit and keeps the block the
same height. Inserting an extra line could legitimately move a site.

| Source | Opening the package | Inside the proof of t(a) | Binding ht and returning | Search |
| --- | --- | --- | --- | --- |
| inline | 1 | 1 | 2 | none |
| named | 1 | 2 | 2 | none |
| hole | 1 | 2 | 2 | one premise |

The first edit changes the assembly. Independent replays must check the
entire new program. Changing `first(ha)` into `first(auto())` also has to
fail without search. Run `lake env python3 scripts/styles.py replacement`
after building the proof tools.
