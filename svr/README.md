# Self-verified Rust

This Lean package connects Alaya proofs to Rust programs. One application
is a proof tool that uses theorems about its own implementation. The program
runs in ordinary Rust. An independent Lean process checks the source link,
execution results, required mathematical claims and permissions.

[Alaya](../README.md) supplies the proof language and the Rust compiler
driver. The [module map](../docs/programs/migration.md) and [repository layout](../docs/programs/repositories.md)
explain how the two libraries fit together.

* [`Svr/`](Svr) defines the models, execution semantics and resource rules.
* [`Checker/`](Checker) contains the entry points for proof checking,
  execution replay and linking.
* [`fixtures/`](fixtures) contains reviewed compiler inputs. The driver
  compares the current Rust build to these inputs.
* [`proofs/`](proofs) groups each example's claims, evidence and
  independent Lean targets. The [Rust sources](../examples) are the
  starting point for editing a proof.

## Start here

Install Elan and rustup. Both packages use the root [Lean version](../lean-toolchain)
and [Rust nightly](../rust-toolchain.toml) with [`cargo alaya`](../docs/compiler.md). Run any of the
following commands from this directory or the repository root.

```sh
cargo alaya
cargo alaya extract
cargo alaya verify core
cargo alaya verify links
```

The [acceptance guide](../docs/programs/acceptance.md) explains the independent
CI groups and optional comparisons. From `svr/`, a plain `lake build`
installs the implementation and linking theorems from the reviewed inputs.

| Question | Author input | Independent target |
| --- | --- | --- |
| Does simplification preserve every evaluation? | [Smart addition](../examples/laws/src/smart_add.rs) and [simplification](../examples/laws/src/simplify_law.rs) | [Svr.Owned.correct](Svr/Runtime/Correct.lean) |
| Can two proved visitors be composed? | [Substitution](../examples/laws/src/substitution_law.rs) and [runtime](../examples/substitution/src/lib.rs) | [TransformProof](proofs/substitution_law/TransformProof.lean) and [ComposeBook](proofs/composition/ComposeBook.lean) |
| Can a client keep its proof when a mutable borrow provider changes? | [Safe](../examples/borrowing/src/safe.rs), [raw](../examples/borrowing/src/raw.rs) and [client](../examples/borrowing/src/scoped.rs) | [BorrowExperiment](proofs/borrowing/BorrowExperiment.lean) |
| Does the client return the result it proved bounds for? | [Public laws](../examples/limits/src/laws.rs), [client](../examples/limit-client/src/proofs.rs) and [closed client](../examples/limit-client/src/direct.rs) | [LimitLink](proofs/limits/LimitLink.lean) |
| Does substitution work under a lambda? | [Typed proof](../examples/laws/src/transport.rs) | [TransportBook](proofs/typing/TransportBook.lean) |

## Specify a Rust type or operation

Use [`Model::Value`](../crates/alaya/src/spec/instances.rs) for the value a contract
sees. `Ownable` adds a resource predicate for boxes and exclusive loans.
A [`#[spec]` trait](../examples/contracts/src/selectors.rs) declares ghost members and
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
lake build svr-proof
cargo build --locked -p alaya -p laws
mkdir -p out
.lake/build/bin/svr-proof --profile zero catalog > out/zero.json
../target/debug/alaya-elab out/zero.json ../examples/laws/src/smart_add.rs > out/add.json
lake env .lake/build/bin/svr-proof --profile zero check --no-search out/add.json
```

The CLI checks an elaborated program. The installed theorem also fixes the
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
