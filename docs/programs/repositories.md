# Repository layout

SVR is the root [Lake package](../../lakefile.toml). The three tool libraries
share one Lean toolchain and lockfile. The [Cargo workspace](../../Cargo.toml)
builds the Rust tools, examples and validation packages as separate crates.

## Tools

| Location | Responsibility |
| --- | --- |
| [`Alaya`](../../Alaya.lean) | Mathematical terms, checked rules and proof evidence. [`Alaya.Language`](../../Alaya/Language) handles proof modules. |
| [`LifetimeLogic`](../../LifetimeLogic.lean) | Permission states, legal transitions, loan identities and observations. [`LifetimeLogic.Noel`](../../LifetimeLogic/Noel.lean) adds a spatial interpretation. |
| [`Svr`](../../Svr.lean) | Rust graphs, the executable machine, specifications, verification conditions, total correctness and linking. |
| [`Checker`](../../Checker/Language.lean) | Standard Lean executable for proof and program checks. |
| [`crates/`](../../crates) | Rust APIs, elaboration, macros and the public `cargo-alaya` plugin. |

The default `lake build` builds the libraries and standard checker. Tool
imports and Rust path dependencies are checked by the
[layer tests](../../scripts/verification.py).

## Examples, tests and experiments

| Location | Contents |
| --- | --- |
| [`examples/`](../../examples) | Runnable Cargo projects and proof modules, including the [downstream search-tree workspace](../../examples/search-tree). |
| [`AlayaTest`](../../AlayaTest.lean), [`SvrTest`](../../SvrTest.lean) | Lean unit tests, mutation tests and checked test inputs. |
| [`tests/`](../../tests) and each crate's `tests/` | Integration programs, differential runners and Rust unit tests. |
| [`Bench/`](../../Bench) | Benchmark implementations and synthetic workloads. |
| [`validation/driver/`](../../validation/driver) | Local Cargo extension for inspecting specific models, extracting compiler data and running the acceptance groups. |
| [`validation/lean/`](../../validation/lean/Validation) | Concrete interpretations and checker profiles used by the validation suite. |
| [`validation/programs/`](../../validation/programs) | Recursive Rust visitors with separate ownership semantics. |
| [`validation/producers/`](../../validation/producers), [`validation/tools/`](../../validation/tools) | Proof producers, solvers and exporters. |
| [`validation/tests/`](../../validation/tests) | Runtime tests, Lean controls and proof dependency audits. |
| [`validation/fixtures/`](../../validation/fixtures), [`validation/proofs/`](../../validation/proofs) | Reviewed compiler inputs, proofs and link experiments. |

## Run the checks

```sh
lake build Alaya Alaya.Language
lake build LifetimeLogic
lake build Svr
lake test
cargo alaya verify examples
cargo alaya verify
```

To add an example, add a Cargo target to an example package or create a
new package in `examples/`. The [runner](../../validation/scripts/examples.py)
uses Cargo metadata to discover the workspace and target names. It checks
each target with the public verification path. A new project can supply
its own interpretation in [package metadata](../modules.md).

The other [acceptance groups](acceptance.md) include an isolated
[client replay](../../validation/scripts/links.py). The client checks its
proofs against the public interface before linking the implementation.
