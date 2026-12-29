# Owned expression transformations

The [simplifier](programs/expressions/src/simplifier.rs) and
[substitution visitor](programs/substitution/src/lib.rs) move recursive
expression trees. This experiment studies a source-linked semantics that
covers operations beyond the ordinary Rust CFG verifier.

The [compiler comparison](../../tests/differential/compiler/driver/src/trees.rs)
projects typed HIR and compares it with the [reviewed syntax](fixtures).
Lean checks the actual Rust text against that syntax in
[Runtime.Source](lean/Transforms/Runtime/Source.lean) and
[Substitution.Source](lean/Transforms/Substitution/Source.lean). The
[refinement proof](lean/Transforms/Substitution/Refinement.lean) connects
execution with the [mathematical library](../../examples/laws).
The [producer](producer) supplies candidate evidence. The
[replay checker](lean/Transforms/ReplayMain.lean) consumes the recorded
[proofs](proofs) in a separate process.

Run these commands from the repository root.

```sh
cargo xtask extract
cargo build --manifest-path experiments/Cargo.toml --locked -p expression-search
lake -d experiments/expression-transforms build svr-check TransformProof ComposeBook Polynomial Transforms.Runtime.Correct
lake -d experiments/expression-transforms env python3 experiments/expression-transforms/tests/replay.py
lake -d experiments/expression-transforms env python3 experiments/expression-transforms/tests/compose.py
```

The [replay guide](../../docs/programs/replay.md) and
[substitution guide](../../docs/programs/substitution.md) describe the
source assumptions, incorrect inputs and theorem statements.
