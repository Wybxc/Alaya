# Self-verified Rust (SVR)

[![Lean and Rust CI](https://github.com/Wybxc/Alaya/actions/workflows/ci.yml/badge.svg)](https://github.com/Wybxc/Alaya/actions/workflows/ci.yml)
[![License](https://img.shields.io/badge/license-Apache--2.0-blue)](LICENSE)

SVR verifies ordinary Rust functions with Lean 4. `cargo alaya` starts
from the functions Cargo selects, reads the MIR used by the borrow checker
and checks the supported bodies even when they have no contracts.
Add clauses to state a stronger guarantee or put `proof! { ... }` at
the statement where you need to prove a verification condition.

By default, SVR checks [partial correctness](docs/programs/pure.md#correctness-modes)
(WP). It verifies safety and the contract whenever the function returns.
Add `#[alaya::total]` to require termination as well (TWP). The driver
reports `[TWP inferred]` when it proves termination automatically.

[Alaya](Alaya) provides the independent mathematical proof language.
[LifetimeLogic](LifetimeLogic) defines loan permissions and observations.
[SVR](Svr) connects both to Rust execution and checks that each verified
function meets its contract.

| I want to | Start here |
| --- | --- |
| Check a function without a contract | [Ordinary Rust and inline proofs](examples/getting-started/examples/inline.rs) and the [verification guide](docs/programs/pure.md) |
| Check a loop or recursive call | [An indefinite service](examples/proof-mode/examples/serve.rs), [recursive functions](examples/getting-started/examples/recursion.rs) and [decreasing measures](docs/programs/pure.md#recursive-functions) |
| Write a proof | [Proof functions](examples/proofs/src/steps.rs) and the [language guide](docs/language.md) |
| Prove a borrow or frame a call | [Resource proof mode](docs/proof-mode.md), [generic proofs](examples/proof-mode/src/lib.rs) and [inline calls](examples/proof-mode/examples/fields.rs) |
| Specify ownership across a loop | [Spatial assertions](docs/proof-mode.md#use-one-assertion-at-a-contract-a-loop-and-a-statement) and a [two-field transfer](examples/proof-mode/examples/transfer.rs) |
| Combine induction with spatial reasoning | [Joining list segments](examples/proof-mode/examples/segments.rs) and [ordered words and outcome sets](examples/proofs/examples/judgments.rs) |
| Use a recursive predicate at a loop | [Linked-list reversal](examples/proof-mode/examples/reverse.rs) and the [predicate guide](docs/programs/predicates.md) |
| Call an abstract operation | [Two counter attempts](examples/proof-mode/examples/operations.rs) and [an indexed exchange](examples/proof-mode/examples/replace.rs) |
| Explore the proof language design | [Target proof corpus](docs/target-proofs/README.md) and [current support](docs/styles.md#target-proofs-and-current-support) |
| Publish a logic library | [A search tree and its client](examples/search-tree) and the [module guide](docs/modules.md) |
| Verify a Rust function | [A maximum with three postconditions](examples/getting-started/src/lib.rs) and the [contract guide](docs/programs/pure.md) |
| Call a verified workspace function | [A client and two library calls](examples/getting-started/examples/peak.rs) and [cross-crate verification](docs/programs/pure.md#call-a-workspace-library) |
| Apply a mathematical lemma to a Rust implementation | [A multiplication shortcut](examples/getting-started/examples/scaled.rs) and [`#[using]`](docs/programs/pure.md#use-a-proved-lemma) |
| Verify a private integer model | [A counter](examples/getting-started/examples/counter.rs) and [`.model()`](docs/programs/models.md#expose-a-private-integer-field) |
| Give a type a model | [An expression datatype](tests/differential/compiler/registry/src/expression.rs) and [`Model::Value`](docs/programs/models.md) |
| Require a proof from each implementation | [An ordering trait](examples/getting-started/examples/ordered.rs) and [associated laws](docs/programs/models.md#associated-laws) |
| Specify a trait and choose an implementation | [Two selectors and one shared guarantee](examples/contracts/src/selectors.rs) |
| Verify a program | [Borrowing](docs/programs/borrowing.md) and [cross-crate contracts](docs/programs/cross-crate.md) |
| Use the logic library independently | [Rust tactics](docs/rust.md) or [Lean terms](#try-the-expression-library-in-lean) |

The [architecture guide](docs/architecture.md) explains which parts
are shared and what each check establishes. For changes to a proof
expression, a library or an execution model, see [Extending Alaya](docs/extending.md).

## Check Rust proofs

Install [rustup](https://rustup.rs/) and [Elan](https://lean-lang.org/install/).
The checkout pins [Rust](rust-toolchain.toml) and [Lean](lean-toolchain).
Run `cargo alaya` from an example package, or select its manifest from the
repository root. Both forms invoke the [public plugin](crates/cargo-alaya).

```sh
cargo alaya --manifest-path examples/getting-started/Cargo.toml --lib --deny-unverified
cargo alaya --manifest-path examples/getting-started/Cargo.toml --example inline
cargo alaya --manifest-path examples/borrowing/Cargo.toml --lib --features raw
cargo alaya --manifest-path examples/proofs/Cargo.toml --lib --no-search
cargo alaya --manifest-path examples/proof-mode/Cargo.toml --example reverse --no-search --deny-unverified
cargo alaya --manifest-path examples/laws/Cargo.toml --module addition --no-search
cargo alaya inspect --manifest-path examples/contracts/Cargo.toml --lib
```

Run `cargo xtask test-examples` to check [every example](examples).
The runner discovers independent workspaces and invokes `cargo alaya` with
strict coverage for all their targets. The [repository guide](docs/programs/repositories.md)
describes the toolchain, downstream projects, tests and benchmarks.

Cargo selects the workspace members, targets and features. Use
`cargo alaya --workspace --all-targets --all-features` to check all
configurations selected by those flags. `inspect` prints one JSON
report per target in a `targets` array. `--no-search` skips solver calls for proof
holes. The independent checker still verifies every proof and the arithmetic
obligations of pure programs.

`cargo alaya check` reports unsupported bodies and fails on an unproved
verification condition. Use `--deny-unverified` to require coverage of
the whole selection. [Publishing](docs/modules.md) with `cargo alaya build`
also requires strict coverage. It records the checked CFG and public
slots, and can [reuse client proofs](docs/programs/pure.md#reuse-a-client-proof)
across changes in the provider. For the default acceptance suite use
`cargo xtask test`. The [test guide](docs/testing.md) lists smaller groups.

## Verify a Rust function

A plain library can start without any dependency on Alaya.

```rust
pub fn step(x: u8) -> u8 {
    if x < 255 { x + 1 } else { x }
}
```

Run `cargo alaya --lib` in the [package](docs/compiler.md#a-separate-cargo-target).
The guard makes the addition safe. Returning `x + 1` unconditionally
leaves an overflow obligation for `x = 255`, including in release builds.

With the [Rust API](crates/alaya), the same program can explain a
specific step and give callers a guarantee.

```rust
#[alaya::ensures(result >= x)]
pub fn step(x: u8) -> u8 {
    if x < 255 {
        alaya::proof! { auto() }
        x + 1
    } else {
        x
    }
}
```

Replace `auto()` with `_` to see the branch assumptions and remaining
goal at this location. The [program guide](docs/programs/pure.md) covers
named evidence, mutable references, optional contracts and replay.

## Try a proof

The [values example](examples/proofs/src/values.rs) passes on an
existential without choosing a witness.

```rust
#[alaya::module]
pub mod example {
    pub fn unpack<A>(r: fn(A) -> Prop, h: exists!(x: A, r(x))) -> exists!(x: A, r(x)) {
        h
    }
}
```

Add the [`alaya` crate](crates/alaya) to an edition 2024 library, copy
[`rust-toolchain.toml`](rust-toolchain.toml) to its workspace root
and put the module in `src/lib.rs`. From the Alaya checkout, check that library
with `cargo alaya --manifest-path ../example/Cargo.toml --lib --no-search`.
See [using another Cargo target](docs/compiler.md#a-separate-cargo-target).

## Try the expression library in Lean

Alaya uses Lean 4.34.1 and its bundled libraries. The workspace also pins Noel for resource proofs.
Run `lake build` and `lake -d tests test` from the root without installing Rust.

Save the following as `Try.lean` in the checkout. Run `lake env lean Try.lean`
to check it. The example is silent on success.

```lean
import Alaya

open Alaya Alaya.Prelude

def increment : Raw := quote% (fun n : Nat => n + 1)
#guard (typeOf sig increment).toOption == some (.arr (.con "Nat") (.con "Nat"))

def generated : Nat → Nat := unquote% increment
example : generated 41 = 42 := rfl

def certified : ClosedCorrespondence I increment (nat ⇒ᵀ nat) generated :=
  Correspondence.ofCheck rfl rfl
```

`quote%` builds a syntax tree and `unquote%` generates a Lean expression.
Here `I` is the [interpretation](docs/libraries.md#where-do-constants-get-their-meaning)
provided by the default library. The first `rfl` in `ofCheck` verifies that
the input checks at the requested type. The second proves that its meaning
agrees with the generated function.
Try replacing `generated` in the last definition with `(fun n => n + 2)`.
The type still matches, but the proof fails.

## Use Alaya in a Lean project

Use the [same toolchain](lean-toolchain) and add this dependency to
`lakefile.toml`. Run `lake update svr` and then `lake build`. Commit the
resulting `lake-manifest.json` to keep the selected revision reproducible.

```toml
[[require]]
name = "svr"
git = "https://github.com/Wybxc/Alaya.git"
rev = "main"
```

Use `import Svr` for program verification or `import LifetimeLogic` for loan reasoning. For proofs, start with `import Alaya`. Use `import Alaya.Core` for the typed mathematical terms and their
semantics without the standard libraries, reflection notation or JSON support.

## What do you want to do?

| Task | Guide |
| --- | --- |
| Write a proof, an assertion or a custom solver in Rust | [Write proofs in Rust](docs/rust.md) |
| Check a certificate or import a theorem in Lean | [Check a proof from another process](docs/proofs.md) |
| Compare authored proofs and target proofs | [Choose a proof style](docs/styles.md) |
| Implement a producer in another language | [Proof interchange format](docs/protocol.md) |
| Read and reconstruct named evidence for one claim | [Evidence and relative completeness](docs/evidence.md) |
| Understand symbolic branches, witnesses and automation | [What is a proof program?](docs/obligations.md) |
| Estimate checking time and compare reflection strategies | [Measure replay cost](docs/performance.md) |
| Diagnose a type error, reduce a term or match under a binder | [Check and transform terms](docs/terms.md) |
| Define a polymorphic function or recurse over a tree | [Write specification functions](docs/functions.md) |
| Register a Lean function, combine libraries or reuse a proof | [Build a library](docs/libraries.md) |
| Reuse checked bodies and proofs after a change | [Work with incremental registries](docs/incremental.md) |
| Translate between Lean and Alaya and prove agreement | [Quote and unquote expressions](docs/reflection.md) |
| Reuse one existing closed fact | [Check an exact theorem reference](docs/replay.md) |
| Exchange raw expressions with another program | [Read and write JSON](docs/wire.md) |
| Understand the assumptions behind a result | [What a successful check guarantees](docs/guarantees.md) |
| Compare Alaya with Verus and MirrorCore | [Related work](docs/related-work.md) |

## Scope and proof status

Alaya supports simply typed functions with explicit type arguments on
polymorphic declarations. It includes logic, booleans, natural numbers and
lists. The checker also includes integers. The [tree example](examples/laws/lean/Laws/Math/Tree.lean)
shows how to add another datatype. The [integration suite](tests/README.md)
relates selected executable fragments to their mathematical models, with
[explicit assumptions](docs/programs/compiler.md). The current theorems
cover those fragments. Arbitrary Rust programs and unrestricted recursion
remain outside their scope.

Lean proofs cover type checking, β-reduction and [unfolding a named
function](Alaya/Spec/Unfold.lean). See [what a successful check
guarantees](docs/guarantees.md) for the precise statements, their assumptions
and how to inspect them in Lean.

## Contributing

The root Cargo and Lake packages build the public tools. Place downstream
projects in [examples/](examples), unit tests in the owning crate's `tests/`
directory and cross-package checks in [tests/](tests). Lean tests have
separate roots for [SVR](tests/lean/SvrTest.lean), [Alaya](tests/lean/AlayaTest.lean)
and [lifetime logic](tests/lean/LifetimeLogicTest.lean).
For a verifier change include an accepted input and a counterexample.

```sh
lake build
lake -d tests test
cargo build --workspace --locked
cargo xtask test
```

## License

[Apache License 2.0](LICENSE)
