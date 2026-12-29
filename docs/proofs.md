# Check a proof from another process

You need a Lean checkout of Alaya, a **claim you have chosen**, and a
**certificate** from a proof producer. Choose the library you intend to use
before accepting any files. The producer can be offline during checking.

## Ask a Rust solver to fill a Lean goal

The [request](../experiments/proof-strategies/tests/Request.lean) quotes the Lean proposition
`∀ x y : Nat, (x + 0) * ((y + 0) + 0) = x * y`. It permits only
`Nat.add_zero`. A [Rust solver](../experiments/proof-strategies/src/bin/solve.rs) reads
a copy from standard input, introduces variables, rewrites and emits a
certificate on standard output. The verifier keeps the original request.

```sh
lake -d experiments/proof-strategies build alaya-check
lake env lean --run experiments/proof-strategies/tests/Request.lean > /tmp/alaya-claim.json
cargo run --manifest-path experiments/Cargo.toml --locked -p strategies --bin solve < /tmp/alaya-claim.json > /tmp/alaya-proof.json
lake -d experiments/proof-strategies exe alaya-check /tmp/alaya-claim.json /tmp/alaya-proof.json
```

The solver can be removed after the third command. Run the last command
again with the same two files to check the theorem. If you delegate the
search to another machine, send a copy of the claim and accept only the
proof file in return.

## Try a proof by induction

This example uses the [Rust client](rust.md) to produce test files. Run
these commands from the repository root.

```sh
lake -d experiments/proof-strategies build alaya-check
cargo run --manifest-path experiments/Cargo.toml --locked -p strategies -- /tmp/alaya-proofs
lake -d experiments/proof-strategies exe alaya-check /tmp/alaya-proofs/induction.claim.json /tmp/alaya-proofs/induction.proof.json
```

A successful check prints a JSON object with `"ok":true` and exits with status zero.

The writer also takes optional rewrite claims after the output directory.
For instance, the [replay test](../experiments/proof-strategies/tests/replay.rs)
supplies [addition](../experiments/expression-transforms/proofs/replay/addition.claim.json) and
[product](../experiments/expression-transforms/proofs/replay/product.claim.json). The test checks the
[actual visitor](../experiments/expression-transforms/programs/expressions/src/simplifier.rs) against
the expected result before handing the claim to the proof producer.

```sh
cargo run --manifest-path experiments/Cargo.toml --locked -p strategies -- /tmp/alaya-proofs \
  experiments/expression-transforms/proofs/replay/addition.claim.json experiments/expression-transforms/proofs/replay/product.claim.json
```

The claim asks for associativity of append for every element type. It
allows just three library rules. The producer proves the empty list case
and the induction step and combines them using `List.induction`. Even
though the default catalog contains `List.append_assoc`, a certificate
citing it would be rejected.

See [seven worked comparisons](styles.md) for alternative strategies.

For convenience the example writer saves both files. In an application,
have the verifier construct or review the claim independently. A program
that accepts both documents from an untrusted sender allows the sender to
choose the question, its assumptions, definitions and allowed rules.

## Choose the library and the question

```sh
lake -d experiments/proof-strategies exe alaya-check catalog
lake -d experiments/proof-strategies exe alaya-check --expressions catalog
lake -d experiments/proof-strategies exe alaya-check --expressions /tmp/alaya-proofs/simplify-sound.claim.json /tmp/alaya-proofs/simplify-sound.proof.json
```

The standard profile contains logic, natural numbers, integers, booleans
and lists. The second profile adds an [expression datatype](../examples/laws/lean/Laws/Math/ExpressionModel.lean)
and [proved equations](../examples/laws/lean/Laws/Math/Expressions.lean). Without
`--expressions`, the checker rejects a claim mentioning the unknown type
`Expr`. A catalog describes available types and rule statements for a
producer. The CLI chooses their mathematical meanings from its compiled
Lean libraries.

A claim can have type parameters, local variables, assumptions and new
[specification functions](functions.md). Each function body is checked in
order. The result is a theorem of type `Claim.holds lib claim`. Informally,
for every type assignment and every value of the local variables, the
assumptions imply the target in the chosen, extended library.

## Read an error

Try a proof of another proposition.

```sh
lake -d experiments/proof-strategies exe alaya-check /tmp/alaya-proofs/integer.claim.json /tmp/alaya-proofs/even.proof.json
```

Both examples define a predicate called `even`. One takes integers, the
other naturals. The checker reconstructs the derivation in the requested
library and reports the first failing step. Exit status 1 indicates a
rejected input or checker error. Status 2 indicates incorrect CLI arguments.

- `phase` distinguishes decoding, declarations, catalog selection, scope
  checking, proof steps, conclusion checking and kernel checking.
- `step` and `scope` are zero-based IDs where available. Scope 0 is implicit.
- For a conclusion mismatch compare the actual target and the root context.
  Equal-looking expressions can still require an explicit conversion.

See the [proof protocol](protocol.md) for the exact fields. Use
`lake -d experiments/proof-strategies env experiments/proof-strategies/.lake/build/bin/alaya-check` after building if your caller needs
to keep Lake's build output separate from checker output.

## Keep a checked proof inside Lean

The following Lean file fixes the goal `∀ P : Prop, P → P` and checks a
three-step proof. Save it as `Try.lean` and run `lake env lean Try.lean`.

```lean
import Alaya.Protocol.Proof
import Alaya.Library.Proof
import Lean

open Alaya.Proof

def identityProblem : Claim := {
  name := "identity"
  target := all .prop (binary "Imp" (.var 0) (.var 0))
}

def proposal : Certificate := {
  scopes := #[⟨0, .variableOf .prop⟩, ⟨1, .assumption (.var 0)⟩]
  steps := #[⟨2, .hyp 0⟩, ⟨1, .intro 0⟩, ⟨0, .intro 1⟩]
  conclusion := 2
}

run_meta do
  match ← validateAndStage Catalog.standard identityProblem proposal `identityChecked with
  | .error e => throwError "{repr e}"
  | .ok (_, ready) => Lean.setEnv ready

example : Claim.holds Alaya.Collections.lib identityProblem := identityChecked
example (P : Prop) (hp : P) : P := identityChecked Fin.elim0 P hp
```

`validateAndStage` returns the declaration and its checked successor
environment. Adopt that environment immediately to publish the theorem.
Saving a successor across intervening updates would discard those updates.
For standalone checks, `validate` returns the declaration alone and
leaves the caller's environment unchanged. `candidate` prepares an
unchecked declaration for timing or inspection.

For a complete file-based example see [ModelReplay.lean](../tests/lean/AlayaTest/ModelReplay.lean).
Lean quotes its own claim, reads a saved certificate, proves a native
theorem and exposes it as a rule for another proof. Run
`lake -d tests build AlayaTest.ModelReplay` without installing Rust. Changing the
order would be circular, so the initial catalog excludes this rule.

To add your own profile, supply a [library](libraries.md), its Lean name
and a list of theorem schemas to [`Proof.Environment`](../Alaya/Proof/Kernel/Problem.lean).
Use `rule%[lib] "id" theoremName` for a theorem whose type is supported by
[quotation](reflection.md). The [standard profile](../Alaya/Library/Proof.lean)
includes polymorphic examples. The final theorem type refers to the actual
library constant. Pin your library revision alongside archived claims.

## Choose the right result

`dependencies` lists direct catalog references reachable from the chosen
conclusion. The checker also checks permissions on submitted steps outside
this slice. A successful check answers the claim. To assess the source
proof, transitive assumptions of library theorems or a computation in
another language, see [guarantees](guarantees.md).

For the smaller case of selecting a single existing, closed Lean fact,
use [exact reference replay](replay.md).
