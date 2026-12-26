# Alaya

[![Lean and Rust CI](https://github.com/Wybxc/Alaya/actions/workflows/ci.yml/badge.svg)](https://github.com/Wybxc/Alaya/actions/workflows/ci.yml)
[![License](https://img.shields.io/badge/license-Apache--2.0-blue)](LICENSE)

Alaya lets you write a proof tool in Rust and check its output independently
in Lean 4. It also works as a standalone Lean library for defining logical
functions, transforming typed expressions and reasoning about their meaning.

A proof producer receives a claim and returns a certificate. The verifier
chooses the mathematical library, statement, assumptions and allowed rules.
Alaya reconstructs the derivation and asks the Lean kernel to check a proof
of the original claim. You can keep the evidence and discard the producer.

## Try a proof

Install [Elan](https://lean-lang.org/install/). The project pins Lean
4.34.1 and uses its bundled libraries. The Lean tests include a
[saved proof](AlayaTest/ModelReplay.lean) generated in Rust. They run
without a Rust installation.

```sh
git clone https://github.com/Wybxc/Alaya.git
cd Alaya
lake build
lake test
```

With a current stable Rust toolchain, try the following
[proof of list associativity](rust/client/src/surface.rs).

```rust
use alaya::theorem;

#[theorem]
#[ensures((xs ++ ys) ++ zs == xs ++ (ys ++ zs))]
fn append_assoc<A>(xs: List<A>, ys: List<A>, zs: List<A>) {
    match xs {
        Nil => {}
        Cons(_, tail) => append_assoc(tail, ys, zs),
    }
}
```

The recursive call uses the induction hypothesis for the tail. Both
branches must close. Generate the example files, then check the result
in a separate process.

```sh
lake build alaya-check
cargo run --locked -p alaya-examples -- /tmp/alaya-proofs
lake exe alaya-check /tmp/alaya-proofs/surface-program.claim.json /tmp/alaya-proofs/surface-program.proof.json
```

The result reports `"ok":true`. Its three dependencies are list induction
and the two equations for append. Keep the claim and change the proof
file to `surface-calc.proof.json` to check a more explicit calculation.
In an application, supply your own claim independently of the producer.

## Try the expression library in Lean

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
shows how to add another datatype. Alaya does not verify Rust programs
or accept arbitrary recursive definitions.

Lean proofs cover type checking, β-reduction and [unfolding a named
function](Alaya/Spec/Unfold.lean). See [what a successful check
guarantees](docs/guarantees.md) for the precise statements, their assumptions
and how to inspect them in Lean.

## Contributing

Run the relevant checks from the repository root. Lake discovers the Lean
files in [AlayaTest](AlayaTest/) automatically. The Rust tests include the
guide examples and cross-process replay. For changes to the checker,
include a small accepted input and an example of the error it should reject.

```sh
lake test
cargo fmt --all --check
cargo clippy --workspace --all-targets --locked -- -D warnings
cargo test --workspace --locked
```

## License

[Apache License 2.0](LICENSE)
