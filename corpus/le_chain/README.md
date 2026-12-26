# Composing three integer inequalities

**Read for the two joins.** With ab, bc and cd in order, reach a ≤ d.
All variants use the standard integer order. In particular none registers
the four-point goal as a reusable rule.

## Same evidence, different presentation

### Proof application

<!-- sample term closed -->
[term.rs](term.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod order {
    pub fn le_chain(
        a: Int,
        b: Int,
        c: Int,
        d: Int,
        ab: Proof<{ a <= b }>,
        bc: Proof<{ b <= c }>,
        cd: Proof<{ c <= d }>,
    ) -> Proof<{ a <= d }> {
        Int::le_trans(Int::le_trans(ab, bc), cd)
    }
}
```
<!-- /sample -->

The abbreviation omits mathematical arguments, never evidence. It is
short and specifies the parenthesization. To say what the inner call
proved, the reader must reconstruct the endpoints from ab and bc.

### Name the reusable interval

<!-- sample named closed -->
[named.rs](named.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod order {
    pub fn le_chain(
        a: Int,
        b: Int,
        c: Int,
        d: Int,
        ab: Proof<{ a <= b }>,
        bc: Proof<{ b <= c }>,
        cd: Proof<{ c <= d }>,
    ) -> Proof<{ a <= d }> {
        let ac: Proof<{ a <= c }> = Int::le_trans(ab, bc);
        Int::le_trans(ac, cd)
    }
}
```
<!-- /sample -->

This is my choice if a ≤ c will be used again. The type states the
intermediate result without a visit to another definition. A reader can
replace the right side with a longer block without touching the last line.

### Put a reason next to each step

<!-- sample rows closed -->
[rows.rs](rows.rs) · **Replayed without search**

```rust
#[svr_proof::module]
pub mod order {
    pub fn le_chain(
        a: Int,
        b: Int,
        c: Int,
        d: Int,
        ab: Proof<{ a <= b }>,
        bc: Proof<{ b <= c }>,
        cd: Proof<{ c <= d }>,
    ) -> Proof<{ a <= d }> {
        calc! {
            a <= b => ab;
            b <= c => bc;
            c <= d => cd;
        }
    }
}
```
<!-- /sample -->

My default for a chain intended to explain a calculation. Each row
contains a complete assertion and its reason. Repetition is cheap with
one-letter terms. When a middle expression is long the duplication hides
the change. Compare [the reverse calculation](../reverse_reverse/README.md).

### Carry the previous endpoint

<!-- sample carry draft -->
[carry.rs](carry.rs) · **Layout draft, rustfmt only**

```rust
#[svr_proof::module]
pub mod order {
    pub fn le_chain(
        a: Int,
        b: Int,
        c: Int,
        d: Int,
        ab: Proof<{ a <= b }>,
        bc: Proof<{ b <= c }>,
        cd: Proof<{ c <= d }>,
    ) -> Proof<{ a <= d }> {
        calc! {
            a <= b => ab;
            _ <= c => bc;
            _ <= d => cd;
        }
    }
}
```
<!-- /sample -->

The left slot after the first row denotes exactly the previous right
endpoint. It cannot request search. Here the small saving hardly pays
for the extra convention. The same experiment is more useful on lists.

## Same rows, less evidence

<!-- sample hole search -->
[hole.rs](hole.rs) · **Replayed with explicit holes**

```rust
#[svr_proof::module]
pub mod order {
    pub fn le_chain(
        a: Int,
        b: Int,
        c: Int,
        d: Int,
        ab: Proof<{ a <= b }>,
        bc: Proof<{ b <= c }>,
        cd: Proof<{ c <= d }>,
    ) -> Proof<{ a <= d }> {
        calc! {
            a <= b => ab;
            b <= c => auto();
            c <= d => cd;
        }
    }
}
```
<!-- /sample -->

Only the middle proof is open. Both endpoints remain visible. This makes
the difference between requesting evidence and recovering mathematical
arguments observable without an IDE.
