# Escaping mutable references

## Check ordinary Rust

```sh
cargo alaya -p borrowing --lib --deny-unverified
cargo alaya -p borrowing --lib --features raw --deny-unverified
cargo alaya inspect -p pure --example inline
```

The [compiler callback](../../crates/cargo-alaya/src/rust/borrowck.rs)
runs rustc's normal borrow check. Its consumer supplies the matching MIR
body, borrow set and region inference context. A [loan](../../Svr/Rust/CFG.lean)
carries the borrow and region indices, reservation, optional activation and
NLL end points. A point identifies a statement or the terminator at
`statements.len()`. End points can occur before the closing brace.

[Translation](../../Svr/Program/Lower.lean) uses
[LifetimeLogic permissions](../../LifetimeLogic/Permissions.lean) on
each path. A two-phase reservation allows a parent read while evaluating
arguments, as in `cell.set(cell.value)`. Activation suspends overlapping
access through the parent. Disjoint fields remain available. A call
cannot receive overlapping mutable arguments. An end event removes a
live loan only after its children end.

The verifier checks every projected read and write, including the places
in an inline proof. The marker does not extend any borrow. Write the
proof while the reference is still live in Rust. SVR also checks the
marker’s list of initialized places, so moving one field leaves its
unmoved siblings available to a proof.

For a returned reference the finite model currently allows one input
owner and a single scalar field with matching machine bounds. The callee
returns the field index and final owner values. The caller transfers
and narrows the loan to that field. A raw projection in the
[raw provider](../../examples/borrowing/src/raw.rs) must come from an
exclusive typed field. The projection is sealed until exclusive recovery.
The verifier rejects general pointer operations.

[`increase_max`](../../examples/borrowing/src/client.rs) requires both
fields to be below `i32::MAX`. The maximum could otherwise overflow on
the increment. [`bump_twice`](../../examples/borrowing/src/scoped.rs)
guards both increments and verifies without a contract.

The kernel checks the translation of the submitted data. The original
borrow checking and the extraction of the correct events from rustc
remain compiler responsibilities.

## Check the concrete provider proofs

Run `cargo alaya extract` to compare typed client MIR under both configurations.
[The compiler hook](../../crates/cargo-alaya/src/validation/borrow.rs) checks the selected provider,
the arithmetic, the guard and the control flow of `increase_max` and
`bump_twice`. The providers must differ. Both clients must retain the
same projected operations.

From the repository root, `python3 validation/scripts/borrowing.py` runs the Rust clients under both
providers and checks the corresponding Lean proofs in isolation. It
checks both bytes and modification times for the client source, interface,
proof and compiled client theorems throughout the experiment.

## What the client knows

`Svr.Validation.Borrow.Interface` uses the shared `Contract` relation. A field borrow has an
entry value and a relation on the eventual child value and eventual pair. Every
representable write has a completion. The same side must work for every completion.

* `first_spec` gives the old first component and relates the final first component
  to the returned reference. The second component is preserved.
* `larger` hides which maximal component supplied the reference. The safe and
  raw versions make opposite choices on ties. `BorrowExperiment.different` proves
  their different final pairs on input `(4,4)`.
* `Client.verified` uses only this relational interface. For two i32s whose
  maximum is strictly below `i32::MAX`, loading, incrementing and writing the
  returned reference establishes a new maximum exactly one larger. The entry of
  the returned loan is available immediately. Its final value is resolved later.

## How the proof reaches the Rust code

The Lean printers in `Selector` and `Client` must reproduce the actual Rust
sources byte for byte. The root theorem also checks the crate dispatch source.
For a live, initialized, exclusively held pair, `address` projects a place using
its layout, then `deref` validates provenance, write permission, bounds, alignment,
field and the current permission. Both orders of two four-byte fields are allowed.
`projected` proves equivalence to a direct borrow and `no_alias` rules out a
second exclusive dereference while the first is outstanding. The selector's
comparison and arm choices still have to establish the public relation.

`Tracks.preserved` checks every accepted transition, including nested reborrows.
A name uses an allocation, a generation and a serial within that invocation.
Only the live top can act. `observed` quantifies over all legal future completions.
`can_seal` gives a return path, `completed_stable` prevents later writes from
changing an already resolved value, and `realizes` witnesses arbitrary field writes.
`Traces` includes a reborrow resolved to 17 followed by a parent write of 9.
It also checks early reads, reuse, suspended parents, foreign names and overflow.

[Noel](https://github.com/Wybxc/Noel/tree/a428b5eda14a506cb78e5a7831d5d46c6a8f973b)
interprets the spatial assertions in `Authority` over an exclusive resource per
allocation. `exclusive` forbids duplication. `strong` preserves arbitrary disjoint
frames. `Triple.bind` threads ownership and `Triple.sound` recovers successful
execution and the pure postcondition. A fault cannot satisfy a triple even with
the postcondition `True`. `Client.link` composes this semantics with the pure
client proof. The common conclusion `BorrowExperiment.replacement` includes
successful execution, the original region, sealed loans, valid machine values and
the increased maximum. `BorrowExperiment.framed` states the spatial conclusion.
Both pass the transitive axiom audit.

## A nested client with two branch joins

[`bump_twice`](../../examples/borrowing/src/scoped.rs) takes a pair and an arbitrary
i32 limit. It borrows a maximal field and reborrows that reference inside
a block. Each of the child and parent increments the field if it is below
the limit. The function returns the value copied just before the child ends.

[Blocks](../../Svr/Validation/Borrow/Blocks.lean) renders and evaluates the same syntax
of lexical blocks, checked integer assignments and conditionals. Its
`projection` theorem relates the proof-program projection to a standalone
evaluator with no correctness hypothesis in its inputs. The evaluator
also accepts incorrect providers. The [client proof](../../Svr/Validation/Borrow/BumpProof.lean)
uses a single abstract `Provides` contract. If `b(x)` increments exactly
when x is below the limit and m is the old maximum, the returned integer
is `b(m)`, the final maximum is `b(b(m))`, and the unchosen component is
unchanged. Both results stay in range, including at i32::MAX.

`BorrowExperiment.nested` links that theorem to either actual source, and
`nested_frame` gives its Noel entailment. On input (4,4) with limit 6,
`distinct_finals` checks the returned 5, child final 5, parent final 6 and
the distinct final pairs (4,6) and (6,4). The two compiled clients retain
identical Rust, projected client operations and proof artifacts during
replacement. The logical scope boundary comes from the exact source
projection. The MIR checks confirm the call and guarded additions.

## Scope

This models one invocation in a fresh region and a stack of exclusive reborrows.
An enclosing allocator would have to ensure fresh generations. The fragment has
no pointer arithmetic, casts, deallocation, shared references or concurrency.
The source grammar, layout hypotheses and transition semantics are the frontend
boundary. The MIR comparison checks the actual builds but supplies no compiler
correctness theorem or general result for unsafe Rust. A bad selector has an
explicit counterexample in `Client.lesser_counterexample`. Pointer faults have
separate exact error equations in `Pointer.lean` (namespace `Svr.Borrow.Negative`).
