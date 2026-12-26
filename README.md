# Self-verified Rust

This workspace studies how a Rust library can use theorems about its own proof tools.
The runtime is ordinary Rust. Host code searches for evidence. Lean checks the evidence
against the verifier's program, contract, target and library.

## Build

Use Elan and rustup. Lean 4.34.1 and Rust 1.92.0 are pinned alongside both lockfiles.

```sh
lake build
cargo test --workspace --locked
cargo fmt --all --check
cargo clippy --workspace --all-targets --locked -- -D warnings
```

On machines with limited memory, `bash scripts/build-lean.sh` sequences the
large proof modules before checking the default target. CI uses this path.

## Baseline

[Alaya at 4c7a698](https://github.com/Wybxc/Alaya/tree/4c7a698ca50be34022b8f1fc9caa821450517aad)
supplies the calculus, denotation, open registry, derivation checker, symbolic
execution model, relational WP laws, named evidence, validation theorems
and Rust search API. Both package managers select that revision.
The [runtime](crates/runtime/src/simplifier.rs) and the [per-run proof producer](crates/search/src/lib.rs)
are separated adaptations of its simplifier example, covered by [Apache-2.0](LICENSE-Alaya).
The Rust smoke test runs the implementation and produces candidate derivations.
Its success alone says nothing about universal correctness.

[The compatibility checks](Svr/Baseline.lean) cover the even predicate, a
changed multiplier with a counterexample at two, both directions of reflection,
a polymorphic map error and the upstream Tree extension. The Rust book
[reproves append associativity](ProofBook.lean) with the registered theorem
excluded. The simplifier tests include replacement of an independent goal
by True.

The [upstream proof of polymorphic unfolding](https://github.com/Wybxc/Alaya/commit/037cbd12ce10027573389f59821a5b7925a680f5)
replaces the admission in the original baseline. [Migration checks](Svr/Migration.lean)
audit its transitive dependencies and the shared evidence theorems.
See [the module map](docs/migration.md) and [acceptance requirements](docs/acceptance.md).

## Verified implementation

[The execution semantics](docs/runtime.md) checks the source of the Rust
module and proves the normal-return contract in
[`Svr.Owned.correct`](Svr/Runtime/Correct.lean). The [mathematical induction](crates/examples/src/simplify_law.rs)
is an explicit Rust proof program. Compare [five versions](corpus/simplifier/README.md)
to see why dropping a zero preserves the sum. Lean independently checks
all sixteen obligations of the selected version without search.
Its [addition helper](crates/examples/src/smart_add.rs) is a second
Rust proof with eleven obligations. [Changing its implementation](docs/replay.md#replacing-the-proof-of-the-smart-constructor)
preserves the caller and the caller's evidence.
The execution-to-model refinement, exact fuel bound, source linkage and
proof program checker are new here.

## Replay the simplifier

```sh
lake build
lake env python3 scripts/m2.py --replay-only
cargo build -p svr-search --locked
lake env python3 scripts/m2.py
```

The first replay uses the saved evidence without Cargo. The second asks Lean
for goals and regenerates both sets of evidence, compares them byte for byte,
deletes the temporary producer and launches a fresh Lean checker for every
request. [The installed polynomial theorem](Svr/Replay/Installed.lean) can
also be used directly in Lean.

For a single goal run either command from the root after building.

```sh
lake exe svr-check rewrite fixtures/m2/single.claim.json fixtures/m2/single.rewrite.json
lake exe svr-check run crates/runtime/src/simplifier.rs fixtures/m2/single.claim.json fixtures/m2/single.run.json
```

Change `run` to `without-correct` to load an environment missing the
implementation theorem. The same receipt then fails in the dependency phase.

[Replay costs and failure tests](docs/replay.md) describe the two routes.
Run `bash scripts/extract.sh` to re-extract the implementation. The driver
saves the compiler's MIR in `out/driver/runtime.mir` and compares the lowered
program to the one used by Lean.

## Compose two verified tools

```sh
lake build
lake env python3 scripts/compose.py --replay-only
cargo build --locked -p svr-search
lake env python3 scripts/compose.py
```

[Substitution](docs/substitution.md) uses a [two-function Rust proof](crates/examples/src/substitution_law.rs)
to establish a contract for a second visitor. The [five versions](corpus/variables/README.md)
separate agreement on variables from the induction on trees. A let-bound goal is solved by running
the two Rust functions and checking both results. [ComposeBook](ComposeBook.lean)
contains the native quantified conclusion and kernel rejection tests.

## Replace an implementation with raw pointers

```sh
python3 scripts/m3.py
```

[The borrowing experiment](docs/borrowing.md) links two implementations of
`larger_mut` to an unchanged `increase_max` client and checks both with Noel.
The proof includes nested loans, deferred observations, invalid pointer
operations and an explicit overflow boundary.

## Write proof programs

Start with the [Proof Style Corpus](corpus/README.md) to compare complete
Rust sources at fixed mathematical statements. The [signature guide](docs/signatures.md)
explains explicit proof parameters, packages, local reasoning and calculations.
[Substitution](corpus/environment/README.md) shows how to share a mathematical
definition across induction cases and when to give computation its own row.

```sh
lake build
bash scripts/proofs.sh
```

The [Rust examples](crates/examples/src/core.rs) include structural induction,
nested cases, higher-order expressions and local witness contracts.
Compare [the earlier STLC program](crates/examples/src/stlc.rs) with
[explicit substitution and preservation](crates/examples/src/typing.rs).
The latter binds case evidence directly in patterns and supplies every
proof. Run `lake build TypingBook` to reconstruct both native theorems
and an open beta step under a binder. A [second presentation](corpus/substitution/README.md)
uses the same statements and separates deriving a judgment from
rewriting it. `lake build TransportBook` checks this version with the
specialized cast rules removed. Replay the original fixed input directly
with the following command.

```sh
lake env .lake/build/bin/svr-proof --profile stlc check --no-search proofs/typing/program.json
```

[Proof programs](docs/proof-programs.md) describes the semantics, verifier
inputs, negative tests and the trust boundary.
[Evidence expressions](docs/expressions.md) explains how to refine a
single obligation all the way to a proof with search disabled. See the
[explicit examples](crates/examples/src/evidence.rs) and the Lean
[relative completeness theorem about source text](Svr/Proof/Surface/Module.lean).
The [function roundtrip](docs/completeness.md#explicit-signatures-from-the-same-derivations)
starts with a standalone Alaya derivation and reconstructs an entire
explicit Rust proof function, including its signature and authorization.

[Logical returns](docs/completeness.md) explains the [Rust proof program](crates/examples/src/witness.rs) with an abstract
witness, a client that handles every possible result, and full proofs of
unintroduced contracts. Run `lake build WitnessBook` to check the native
statements and `lake env .lake/build/bin/svr-proof check --no-search proofs/witness/program.json`
to replay just the staged program. The [program completeness
proof](Svr/Proof/Completeness.lean) constructs both the program and the
evidence from a derivation of the fixed public contract.

[Combining proofs](docs/composition.md) explains the shared judgments
and local replacement rules. The [examples](crates/examples/src/composition.rs)
use structured blocks inside proof expressions, including under binders.
Run `lake build CompositionBook` for the native theorems or
`lake env python3 scripts/composition.py` for the four-way replacement
experiment after building the Rust binaries.

## Check a cross-crate update

```sh
lake build
cargo test --workspace --locked --all-features
lake env python3 scripts/m4.py
```

[The library and client experiment](docs/cross-crate.md) exports a predicate,
contract, theorem and Rust strategy. It independently checks three revisions,
measures searches at obligation granularity and forces stale cache hits.
[The explicit client](crates/limit-client/src/direct.rs) binds both
inequalities at each call. [Compare the proofs](corpus/three/README.md)
and follow the same calls through a separately checked universal continuation.
