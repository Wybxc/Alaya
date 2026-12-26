# Alaya

[![Lean CI](https://github.com/Wybxc/Alaya/actions/workflows/ci.yml/badge.svg)](https://github.com/Wybxc/Alaya/actions/workflows/ci.yml)
[![License](https://img.shields.io/badge/license-Apache--2.0-blue)](LICENSE)

Alaya is a Lean 4 library for working with logical expressions as data. You can
write a specification function, inspect or transform its syntax, and prove what
the result means under a chosen interpretation.

The checker recovers a term indexed by its scope and type. Every successful
check includes a proof that erasing the term gives back the exact input. This
makes Alaya useful for tools that receive expressions from other programs.

## Try Alaya

Install [Elan](https://lean-lang.org/install/). Alaya uses Lean 4.34.1 and its
bundled libraries.

```sh
git clone https://github.com/Wybxc/Alaya.git
cd Alaya
lake build
lake test
```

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
| Diagnose a type error, reduce a term or match under a binder | [Check and transform terms](docs/terms.md) |
| Define a polymorphic function or recurse over a tree | [Write specification functions](docs/functions.md) |
| Register a Lean function, combine libraries or reuse a proof | [Build a library](docs/libraries.md) |
| Reuse checked bodies and proofs after a change | [Work with incremental registries](docs/incremental.md) |
| Translate between Lean and Alaya and prove agreement | [Quote and unquote expressions](docs/reflection.md) |
| Check a theorem reference against a fixed target | [Replay proof certificates](docs/replay.md) |
| Exchange raw expressions with another program | [Read and write JSON](docs/wire.md) |
| Understand the assumptions behind a result | [What a successful check guarantees](docs/guarantees.md) |
| Compare Alaya with Verus and MirrorCore | [Related work](docs/related-work.md) |

## Scope and proof status

Alaya supports simply typed functions with explicit type arguments on
polymorphic declarations. It includes logic, booleans, natural numbers and
lists. The [tree example](Alaya/Examples/Tree.lean) shows how to add another
datatype. Alaya does not verify Rust programs or accept arbitrary recursive
definitions.

See [what a successful check guarantees](docs/guarantees.md) for the trust boundary.
The [unfolding theorem](Alaya/Spec/Unfold.lean) currently contains `sorry`.
Lean reports that assumption during the build. The executable checks and tests
can be used independently of the theorem. A passing test suite does not imply
that every theorem is proved.

## Contributing

Run `lake test` from the repository root. Lake discovers the Lean files in
[AlayaTest](AlayaTest/) automatically. For a change to the checker, include a
small accepted input and an example of the error it should reject.

## License

[Apache License 2.0](LICENSE)
