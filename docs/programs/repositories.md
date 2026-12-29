# Repository layout

The [root Cargo workspace](../../Cargo.toml) and [root Lake package](../../lakefile.toml)
build the public toolchain. Each downstream project owns the configuration
needed to run it. The dependency direction is checked in
[CI](../../.github/workflows/ci.yml).

## Tools

| Component | Owns |
| --- | --- |
| [Alaya](../../Alaya.lean) | Mathematical terms and types, definitions, proof language, evidence checking and metatheory |
| [LifetimeLogic](../../LifetimeLogic.lean) | Loan identities, permission transitions, observations and the [Noel interpretation](../../LifetimeLogic/Noel.lean) |
| [Svr](../../Svr.lean) | Rust graphs, operational semantics, specifications, proof obligations, adequacy and linking |
| [Checker](../../Checker/Main.lean) | The standard Lean executable for proof modules and Rust programs |
| [alaya-ir](../../crates/alaya-ir) | Mathematical terms, claims, proof programs and the serialization protocol |
| [alaya-elab](../../crates/alaya-elab) | Deterministic lowering from author syntax to typed mathematical inputs |
| [alaya-search](../../crates/alaya-search) | Candidate evidence for open goals |
| [alaya-macros](../../crates/alaya-macros) and [alaya](../../crates/alaya) | Syntax capture and the public Rust API |
| [svr-ir](../../crates/svr-ir) | Typed CFG, contracts, program points, borrow facts, receipts and client artifacts |
| [svr-rustc](../../crates/svr-rustc) | Compiler callbacks, HIR and MIR lowering, layouts, active declarations and borrow checking facts |
| [cargo-alaya](../../crates/cargo-alaya) | Cargo target selection, linking, diagnostics, verification processes and output publication |

The [architecture guide](../architecture.md) follows a Rust body through
these layers. The Lean checker has its own [input reader](../../Svr/Protocol/Input.lean)
and replay rules. Rust serialization alone gives a program no verification authority.

## Examples, tests and experiments

* [Examples](../../examples) are ordinary user projects. The simple
  [workspace](../../examples/Cargo.toml) contains the getting-started,
  borrowing, contracts and proofs packages. [Laws](../../examples/laws),
  [limits](../../examples/limits) and [search-tree](../../examples/search-tree)
  have independent workspaces. Laws and search-tree supply their own Lean hosts.
* The [target proof corpus](../target-proofs/README.md) is a set of
  design documents. Its proposed arguments and counterexamples can
  change independently of the compiler, examples and test discovery.
* [Tests](../../tests) own reusable fixtures, independent Lean statements,
  mutation cases and compiler comparisons. The [limits integration tests](../../tests/integration/limits)
  add a named solver and check proof reuse across changed providers.
* [Experiments](../../experiments) own the source-linked semantics of
  recursive visitors and alternative mathematical proof producers. These
  projects depend on the public toolchain and the mathematical library in laws.
* [Benchmarks](../../benchmarks) has a separate Lean package for synthetic
  workloads, registration costs and proof replay measurements.
* [Development tools](../../dev/xtask) run the [CI groups](../../dev/ci/verify.sh).
  The [compiler probe](../../tests/differential/compiler/driver) is a test
  executable. It is the only driver that compares specific Rust definitions
  with the reviewed compiler fixtures.

## Run the checks

```sh
cargo build --workspace --locked
lake build
cargo xtask test-examples
cargo xtask test isolation
cargo xtask test
```

[Layer checks](../../tests/regression/layers.py) examine the resolved Cargo
graph, Lean imports and targets, compile-time file loads, checker selection
and the command aliases. [Isolation](../../tests/regression/isolation.py) builds
an explicit list of tool sources outside the checkout, without downstream
projects or test inputs. A fresh crate uses that plugin, then a client in
another workspace imports its theorem and calls a function. A change to the
provider must invalidate the corresponding result.

For a new example, add the package under `examples/` and run
`cargo xtask test-examples`. The [runner](../../tests/integration/examples/verify.py)
discovers manifests and targets from Cargo. New executable cases do not
need an entry in a compiler callback or a central profile registry.
