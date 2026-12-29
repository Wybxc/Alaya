# Research programs

These projects depend on the public libraries. Each owns its executable
inputs, proof formats, Lean entry points and controls.

* [Expression transformations](expression-transforms) connects owned recursive
  visitors to source-specific execution semantics.
* [Proof strategies](proof-strategies) explores Rust evidence producers and
  fresh-process Lean replay.

The [Cargo workspace](Cargo.toml) shares dependencies between experiments.
Each project has its own Lake package. Use `cargo xtask test core` and
`cargo xtask test proofs` from the repository root to run their checks.
For ordinary Rust verification start with [examples](../examples).
