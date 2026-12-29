# Proof strategies

[Submit a claim](tests/Request.lean) to the [Rust producer](src) and
check its decoded certificate with the [Lean replay executable](lean/Strategies/Check.lean).
The checker imports the standard mathematical library and the project-owned
[expression interpretation](../../examples/laws/lean/Laws/Math/Expressions.lean).
The [replay tests](tests/replay.rs) start the checker in a directory
without a solver on its search path.

Run from the repository root.

```sh
lake -d experiments/proof-strategies build alaya-check
cargo test --manifest-path experiments/Cargo.toml --locked -p strategies
```

See [proof replay](../../docs/proofs.md) and [proof styles](../../docs/styles.md)
for the individual producer commands.
