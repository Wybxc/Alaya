# Substitution in an actual Rust visitor

The [runtime](../crates/transform/src/lib.rs) takes ownership of its input,
a 64-bit slot and a shared reference to the replacement. The replacement
may itself contain the slot. Each matching leaf is copied once. There is
no recursive call on the replacement. [Rust tests](../crates/transform/tests/substitution.rs)
exercise both bounds, a missing slot, repeated leaves and a self-reference.

```sh
cargo test --locked -p svr-transform -p svr-driver
bash scripts/extract.sh
lake build TransformProof
```

[The driver](../crates/driver/src/main.rs) builds the original runtime and
passes the resulting rlib to rustc. It checks the typed entry, recursive
calls, slot, shared argument and clone call in the MIR dump for the pinned
compiler. The [extractor](../crates/driver/src/substitution.rs) emits a
small program containing the guard, actions, constructors and operands.
Each branch takes its effect from that program. The source renderer and
evaluator share the same data. The [source theorem](../Svr/Transform/Source.lean)
requires byte equality including the crate root and qualified import.
The implementation theorem also requires the linked expression declaration
and its runtime crate root.

[Execution](../Svr/Transform/Execute.lean) reuses the owned store, moves,
binary construction, left-to-right faults and recursive calls of the first
visitor. Cloning the immutable replacement traverses its tree into fresh
owned boxes. The model abstracts unobservable addresses, allocation failure
and machine stack size. It assumes a valid live shared reference, the
standard derived Clone semantics and the source-to-machine boundary in
[runtime.md](runtime.md). MIR inspection guards the frontend experimentally.
The proof concerns the source semantics.

[Refinement](../Svr/Transform/Refinement.lean) characterizes **every** depth
budget, including the clone traversal. If a leaf matches, its cost is one
plus the height of the replacement. If the slot never occurs, depth is
independent of that height. This implies determinism, termination under
sufficient fuel and absence of invalid moves. The wrong guard and a
double-move mutation have explicit counterexamples.

[The link](../TransformProof.lean) uses the higher-order
[Rust theorem](../crates/examples/src/core.rs) at a finite update.
`Svr.Substitution.correct` proves that for every legal request, normal
result and environment ρ, evaluating the input in ρ updated at the slot
with the value of the replacement in **the old ρ** equals evaluating
the returned tree in ρ. The output satisfies the machine bounds.
The build checks actual references to the Rust theorem, source link and
execution refinement, and audits the resulting transitive axioms.
