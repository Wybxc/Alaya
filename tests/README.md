# SVR validation suite

This directory holds the repository's integration checks and project-specific
models. To verify a Rust example directly, run
`cargo alaya -p pure --all-targets --deny-unverified` from the repository root.
The [example runner](scripts/examples.py) uses the same check across Cargo
workspaces. An ordinary external Rust project can use the
[public plugin](../crates/cargo-alaya) without this suite.

The [local Cargo alias](../.cargo/config.toml) selects a [driver](driver) that
adds `verify`, `extract` and extra inspection data. Some examples also use
project-specific [mathematical profiles](lean/Validation/Checker/Proofs.lean)
to interpret their Rust proof modules. The profiles supply definitions and
laws. Cargo discovers the targets and functions.

The [architecture guide](../docs/architecture.md) describes the proof language, lifetime logic and Rust compiler driver. The [module map](../docs/programs/migration.md) and [repository layout](../docs/programs/repositories.md)
explain how the three libraries fit together.

* [`Svr/`](../Svr) contains the generic CFG semantics, program logic and verifier.
  The [project models](lean/Validation) and [specialized checkers](lean/Validation/Checker)
  live here in the validation suite.
* [`driver/`](driver) adds repository-only inspection and acceptance commands
  to the [Cargo plugin](../crates/cargo-alaya).
* [`programs/`](programs) holds the recursive programs with separate ownership
  models. [`tests/`](tests) holds Rust integration tests and Lean controls. [`tools/`](tools) and
  [`producers/`](producers) prepare data and propose proof certificates.
* [`fixtures/`](fixtures) contains reviewed compiler inputs. The driver
  compares the current Rust build to these inputs.
* [`proofs/`](proofs) groups each example's claims, evidence and
  independent Lean targets. The [Rust sources](../examples) are the
  starting point for editing a proof.

## Which checker runs?

The [Cargo plugin](../crates/cargo-alaya/src/library.rs) reads
`package.metadata.alaya.logic`. An ordinary Rust package uses the
[standard checker](../Checker/Language.lean), `alaya-proof`. The
[laws manifest](../examples/laws/Cargo.toml) selects `svr-proof` and
a profile for each proof module. Both executables call the same
[SVR entry point](../Svr/Verify.lean).

| Profile | Meaning supplied by the project |
| --- | --- |
| `expressions` | [Expressions](lean/Validation/Math/ExpressionModel.lean), evaluation and structural induction |
| `zero`, `simplify`, `substitution` | Restricted sets of rules for [smart addition](lean/Validation/Runtime/Smart.lean), [simplification](lean/Validation/Runtime/Law.lean) and [substitution](lean/Validation/Transform/Law.lean) |
| `trees` | [Binary trees](lean/Validation/Tree/Registry.lean), fold, mirror and induction |
| `stlc` | [Simply typed lambda terms](lean/Validation/Stlc/Profile.lean) and typing rules |
| `limits` | [Public bounds and exact maximum contracts](lean/Validation/Limits/Public.lean) |

Three additional executables support focused tests. [`alaya-check`](lean/Validation/Checker/Main.lean)
replays a proof proposal for a claim, [`svr-check`](lean/Validation/Checker/Replay.lean)
checks execution evidence for the recursive visitors, and
[`svr-link`](lean/Validation/Checker/Links.lean) checks provider and client
artifacts in the limits experiment.

## Start here

Install Elan and rustup. The suite uses the root [Lean version](../lean-toolchain)
and [Rust nightly](../rust-toolchain.toml) with [`cargo alaya`](../docs/compiler.md). Run any of the
following commands from the repository root.

```sh
cargo alaya verify examples
cargo alaya
cargo alaya -p limits -p limit-client --all-targets -F proofs
cargo alaya inspect -p contracts --lib
cargo alaya extract
cargo alaya verify core
cargo alaya verify links
```

The [acceptance guide](../docs/programs/acceptance.md) explains the independent
CI groups and optional comparisons. The default `lake build` builds the tool
libraries and standard checker. Run `lake build LimitLink` to check the
linking theorem against the reviewed inputs.

| Question | Author input | Independent target |
| --- | --- | --- |
| Does simplification preserve every evaluation? | [Smart addition](../examples/laws/src/smart_add.rs) and [simplification](../examples/laws/src/simplify_law.rs) | [Svr.Owned.correct](lean/Validation/Runtime/Correct.lean) |
| Can two proved visitors be composed? | [Substitution](../examples/laws/src/substitution_law.rs) and [runtime](programs/substitution/src/lib.rs) | [TransformProof](proofs/substitution_law/TransformProof.lean) and [ComposeBook](proofs/composition/ComposeBook.lean) |
| Can a client keep its proof when a mutable borrow provider changes? | [Safe](../examples/borrowing/src/safe.rs), [raw](../examples/borrowing/src/raw.rs) and [client](../examples/borrowing/src/scoped.rs) | [BorrowExperiment](proofs/borrowing/BorrowExperiment.lean) |
| Does the client return the result it proved bounds for? | [Public laws](../examples/limits/src/laws.rs), [client](../examples/limit-client/src/proofs.rs) and [closed client](../examples/limit-client/src/direct.rs) | [LimitLink](proofs/limits/LimitLink.lean) |
| Does substitution work under a lambda? | [Typed proof](../examples/laws/src/transport.rs) | [TransportBook](proofs/typing/TransportBook.lean) |

## Specify a Rust type or operation

Use [`Model::Value`](../crates/alaya/src/spec/instances.rs) for the value a contract
sees. `Ownable` adds a resource predicate for boxes and exclusive loans.
A [`#[alaya::model]` trait](../examples/contracts/src/selectors.rs) declares ghost members and
method guarantees. Each implementation supplies the member definitions and
names the existing Rust function. The same type can implement multiple
contracts. See the [model and trait guide](../docs/programs/models.md) for the syntax,
the checked fragments and the connection to Alaya. The separate
[rustc adapter](../docs/programs/compiler.md) checks resolved types and runtime calls.

## Try a proof without search

The author writes functions returning proof values under `#[alaya::module]`.
A proof of existence can be opened locally. A logical witness alone cannot
identify a Rust return value.

```sh
cargo alaya -p laws --module addition --no-search
```

This checks the [smart addition proof](../examples/laws/src/smart_add.rs).
For all five modules run `cargo alaya -p laws`. The installed theorem also fixes the
mathematical target independently and uses a canonical evidence reader.
The [language guide](../docs/language.md)
covers the syntax and [proof guarantees](../docs/programs/completeness.md) describe
exactly which source forms have a construction theorem.

## Execution boundary

Read [by-value semantics](../docs/programs/runtime.md), [replay](../docs/programs/replay.md),
[visitor composition](../docs/programs/substitution.md), [borrowing](../docs/programs/borrowing.md)
and [cross-crate links](../docs/programs/cross-crate.md) for the supported fragments.
The proofs concern these models. Rust compilation and the machine execution
of arbitrary programs remain outside the guarantee.

The runtime simplifier and the per-run proof producer adapt Alaya's
simplifier example under [Apache-2.0](../LICENSE).
