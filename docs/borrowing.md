# Escaping mutable references

Run `python3 scripts/m3.py` at the workspace root. It builds the shared proof once,
runs both Cargo configurations of `svr-borrow`, and emits MIR with overflow checks.
The two selectors must differ. The MIR of `increase_max` must match exactly.
Each provider proof is then checked in isolation. The script checks both bytes and
modification times for the client source, interface, proof and compiled client
theorems throughout the experiment. [One run](../measurements/m3.json) records
the hashes. Compare within a run since compiler outputs can depend on paths.

## What the client knows

`Svr.Borrow.Interface` uses the shared `Contract` relation. A field borrow has an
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

## Scope

This models one invocation in a fresh region and a stack of exclusive reborrows.
An enclosing allocator would have to ensure fresh generations. The fragment has
no pointer arithmetic, casts, deallocation, shared references or concurrency.
The source grammar, layout hypotheses and transition semantics are the frontend
boundary. The MIR comparison checks the actual builds but supplies no compiler
correctness theorem or general result for unsafe Rust. A bad selector has an
explicit counterexample in `Client.lesser_counterexample`. Pointer faults have
separate exact error equations in `Pointer.lean` (namespace `Svr.Borrow.Negative`).
