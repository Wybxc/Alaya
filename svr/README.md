# Self-verified Rust

This workspace studies how a Rust proof tool can use theorems about its
own implementation. The program runs in ordinary Rust. An independent
Lean process checks the source link, execution results, required
mathematical claims and permissions.

[Alaya](../README.md) supplies the proof language and the Rust compiler
driver. The [module map](docs/migration.md) and [repository layout](docs/repositories.md)
explain how the two libraries fit together.

## Start here

Install Elan and rustup. The workspace pins Lean 4.34.1 and the Rust
compiler used by [`cargo alaya`](../docs/compiler.md). Run any of the
following commands from this directory or the repository root.

```sh
cargo alaya
cargo alaya extract
cargo alaya verify core
cargo alaya verify links
```

The [acceptance guide](docs/acceptance.md) explains the independent
CI groups and optional comparisons. From `svr/`, a plain `lake build`
installs the implementation and linking theorems from the reviewed inputs.

| Question | Author input | Independent target |
| --- | --- | --- |
| Does simplification preserve every evaluation? | [Smart addition](crates/examples/src/smart_add.rs) and [simplification](crates/examples/src/simplify_law.rs) | [Svr.Owned.correct](Svr/Runtime/Correct.lean) |
| Can two proved visitors be composed? | [Substitution](crates/examples/src/substitution_law.rs) and [runtime](crates/transform/src/lib.rs) | [TransformProof](TransformProof.lean) and [ComposeBook](ComposeBook.lean) |
| Can a client keep its proof when a mutable borrow provider changes? | [Safe](crates/borrow/src/safe.rs), [raw](crates/borrow/src/raw.rs) and [client](crates/borrow/src/scoped.rs) | [BorrowExperiment](BorrowExperiment.lean) |
| Does the client return the result it proved bounds for? | [Public laws](crates/limits/src/laws.rs), [client](crates/limit-client/src/proofs.rs) and [closed client](crates/limit-client/src/direct.rs) | [LimitLink](LimitLink.lean) |
| Does substitution work under a lambda? | [Typed proof](crates/examples/src/transport.rs) | [TransportBook](TransportBook.lean) |

## Specify a Rust type or operation

Use [`Model::Value`](crates/spec/src/instances.rs) for the value a contract
sees. `Ownable` adds a resource predicate for boxes and exclusive loans.
A [`#[spec]` trait](crates/spec/src/selectors.rs) declares ghost members and
method guarantees. Each implementation supplies the member definitions and
names the existing Rust function. The same type can implement multiple
contracts. See the [model and trait guide](docs/models.md) for the syntax,
the checked fragments and the connection to Alaya. The separate
[rustc adapter](docs/compiler.md) checks resolved types and runtime calls.

## Try a proof without search

The author writes functions returning proof values under `#[alaya::module]`.
A proof of existence can be opened locally. A logical witness alone cannot
identify a Rust return value.

```sh
lake build svr-proof
cargo build --locked -p alaya -p svr-examples
mkdir -p out
.lake/build/bin/svr-proof --profile zero catalog > out/zero.json
../target/debug/alaya-elab out/zero.json crates/examples/src/smart_add.rs > out/add.json
lake env .lake/build/bin/svr-proof --profile zero check --no-search out/add.json
```

The CLI checks an elaborated program. The installed theorem also fixes the
mathematical target independently and uses a canonical evidence reader.
The [language guide](../docs/language.md)
covers the syntax and [proof guarantees](docs/completeness.md) describe
exactly which source forms have a construction theorem.

## Execution boundary

Read [by-value semantics](docs/runtime.md), [replay](docs/replay.md),
[visitor composition](docs/substitution.md), [borrowing](docs/borrowing.md)
and [cross-crate links](docs/cross-crate.md) for the supported fragments.
The proofs concern these models. Rust compilation and the machine execution
of arbitrary programs remain outside the guarantee.

The runtime simplifier and the per-run proof producer adapt Alaya's
simplifier example under [Apache-2.0](LICENSE-Alaya).
