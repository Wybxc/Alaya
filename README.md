# Alaya

[![Lean and Rust CI](https://github.com/Wybxc/Alaya/actions/workflows/ci.yml/badge.svg)](https://github.com/Wybxc/Alaya/actions/workflows/ci.yml)
[![License](https://img.shields.io/badge/license-Apache--2.0-blue)](LICENSE)

Write proofs in Rust, specify what a Rust type means and check the
result in Lean 4. The same language describes a mathematical lemma and
the evidence used by a verified program. The verifier fixes the statement,
assumptions and allowed rules. Lean reconstructs each submitted derivation
and checks a proof of the original claim.

| I want to | Start here |
| --- | --- |
| Write a proof | [Proof functions](examples/proofs/src/steps.rs) and the [language guide](docs/language.md) |
| Publish a logic library | [A search tree and its client](examples/search-tree) and the [module guide](docs/modules.md) |
| Verify a Rust function | [A maximum with three postconditions](examples/pure/src/lib.rs) and the [contract guide](docs/programs/pure.md) |
| Call a verified workspace function | [A client and two library calls](examples/pure/examples/peak.rs) and [cross-crate verification](docs/programs/pure.md#call-a-workspace-library) |
| Apply a mathematical lemma to a Rust implementation | [A multiplication shortcut](examples/pure/examples/scaled.rs) and [`#[using]`](docs/programs/pure.md#use-a-proved-lemma) |
| Verify a private integer model | [A counter](examples/pure/examples/counter.rs) and [`.model()`](docs/programs/models.md#expose-a-private-integer-field) |
| Give a type a model | [An expression datatype](examples/expressions/src/model.rs) and [`Model::Value`](docs/programs/models.md) |
| Require a proof from each implementation | [An ordering trait](examples/pure/examples/ordered.rs) and [associated laws](docs/programs/models.md#associated-laws) |
| Specify a trait and choose an implementation | [Two selectors and one shared guarantee](examples/contracts/src/selectors.rs) |
| Verify a program | [Borrowing](docs/programs/borrowing.md) and [cross-crate contracts](docs/programs/cross-crate.md) |
| Use the logic library independently | [Rust tactics](docs/rust.md) or [Lean terms](#try-the-expression-library-in-lean) |

The [architecture guide](docs/architecture.md) explains which parts
are shared and what each check establishes. For changes to a proof
expression, a library or an execution model, see [Extending Alaya](docs/extending.md).

## Check Rust proofs

Install [rustup](https://rustup.rs/) and [Elan](https://lean-lang.org/install/).
Run these commands from the checkout. The [Cargo command](docs/compiler.md)
uses the [same pinned nightly](rust-toolchain.toml) for the driver, libraries,
programs and proof modules. The first command checks the active proof
modules and pure function contracts in the [worked examples](examples).

```sh
cargo alaya
cargo alaya -p proofs -p laws --lib
cargo alaya -p pure --deny-unverified
cargo alaya -p pure --example scaled --no-search
cargo alaya -p pure --example ordered --no-search
cargo alaya -p laws --module addition --no-search
cargo alaya inspect -p contracts --lib
```

Cargo selects the workspace members, targets and features. Use
`cargo alaya --workspace --all-targets --all-features` to check all
configurations selected by those flags. `inspect` prints one JSON
report per target in a `targets` array. `--no-search` skips solver calls for proof
holes. The independent checker still verifies every proof and the arithmetic
obligations of pure programs.

`cargo alaya build` publishes [replayable interfaces](docs/modules.md).
`--deny-unverified` rejects model and trait declarations without an
interpretation, and selections with no active verification work.
For the full acceptance suite use `cargo alaya verify`. The
[test guide](docs/testing.md) lists smaller groups.

## Verify a Rust function

```rust
use alaya::spec;

#[spec]
#[ensures(result >= a)]
#[ensures(result >= b)]
#[ensures(result == a || result == b)]
pub fn maximum(a: i32, b: i32) -> i32 {
    if a >= b { a } else { b }
}
```

Run `cargo alaya` in the [package](docs/compiler.md#a-separate-cargo-target).
Change the `else` branch to `{ a }` to see a failure when `a < b`.
The [pure function checker](docs/programs/pure.md) uses typed MIR,
machine ranges and a common Lean semantics. A caller can use precisely
the guarantees of a checked contract.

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

The pure Lean package uses Lean 4.34.1 and its bundled libraries.
Run `lake build` and `lake test` from the root without installing Rust.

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
`lakefile.toml`. Run `lake update alaya` and then `lake build`. Commit the
resulting `lake-manifest.json` to keep the selected revision reproducible.

```toml
[[require]]
name = "alaya"
git = "https://github.com/Wybxc/Alaya.git"
rev = "main"
```

Start with `import Alaya`. Use `import Alaya.Core` for the calculus and its
proofs without the standard libraries, reflection notation or JSON support.

## What do you want to do?

| Task | Guide |
| --- | --- |
| Write a proof, an assertion or a custom solver in Rust | [Write proofs in Rust](docs/rust.md) |
| Check a certificate or import a theorem in Lean | [Check a proof from another process](docs/proofs.md) |
| Compare four proof styles on seven theorems | [Choose a proof style](docs/styles.md) |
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
lists. The checker also includes integers. The [tree example](Alaya/Examples/Tree.lean)
shows how to add another datatype. [Self-verified Rust](svr/README.md)
relates selected executable fragments to their mathematical models, with
[explicit assumptions](docs/programs/compiler.md). The current theorems
cover those fragments. Arbitrary Rust programs and unrestricted recursion
remain outside their scope.

Lean proofs cover type checking, β-reduction and [unfolding a named
function](Alaya/Spec/Unfold.lean). See [what a successful check
guarantees](docs/guarantees.md) for the precise statements, their assumptions
and how to inspect them in Lean.

## Contributing

Run the relevant checks from the repository root. Import new Lean tests in
[AlayaTest.lean](AlayaTest.lean). The Rust tests include the
guide examples and cross-process replay. For changes to the checker,
include a small accepted input and an example of the error it should reject.

```sh
lake test
cargo fmt --all --check
cargo clippy --workspace --all-targets --all-features --locked -- -D warnings
cargo alaya verify
```

## License

[Apache License 2.0](LICENSE)
