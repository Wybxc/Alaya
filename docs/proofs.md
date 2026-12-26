# Check a proof from another process

You need a Lean checkout of Alaya, a **claim you have chosen**, and a
**certificate** from a proof producer. Choose the library you intend to use
before accepting any files. The producer can be offline during checking.

## Ask a Rust solver to fill a Lean goal

The [request](../Checker/Request.lean) quotes the Lean proposition
`∀ x y : Nat, (x + 0) * ((y + 0) + 0) = x * y`. It permits only
`Nat.add_zero`. A [Rust solver](../rust/client/examples/solve.rs) reads
a copy from standard input, introduces variables, rewrites and emits a
certificate on standard output. The verifier keeps the original request.

```sh
lake build alaya-check
lake env lean --run Checker/Request.lean > /tmp/alaya-claim.json
cargo run --locked -p alaya-examples --example solve < /tmp/alaya-claim.json > /tmp/alaya-proof.json
lake exe alaya-check /tmp/alaya-claim.json /tmp/alaya-proof.json
```

The solver can be removed after the third command. Run the last command
again with the same two files to check the theorem. If you delegate the
search to another machine, send a copy of the claim and accept only the
proof file in return.

## Try a proof by induction

This example uses the [Rust client](rust.md) to produce test files. Run
these commands from the repository root.

```sh
lake build alaya-check
cargo run --locked -p alaya-examples -- /tmp/alaya-proofs
lake exe alaya-check /tmp/alaya-proofs/surface-calc.claim.json /tmp/alaya-proofs/surface-calc.proof.json
```

A successful check prints one JSON object and exits with status zero.

```json
{"conclusion":41,"dependencies":["List.cons_append","List.induction","List.nil_append"],"name":"append_assoc_by_induction","ok":true,"steps":42}
```

The claim asks for associativity of append for every element type. It
allows just three library rules. The producer proves the empty list case
and the induction step and combines them using `List.induction`. Even
though the default catalog contains `List.append_assoc`, a certificate
citing it would be rejected.

Keep the claim and replace the proof file with `surface-have.proof.json`
or `surface-program.proof.json`. They use the same claim. See
[seven worked comparisons](styles.md).

For convenience the example writer saves both files. In an application,
have the verifier construct or review the claim independently. A program
that accepts both documents from an untrusted sender allows the sender to
choose the question, its assumptions, definitions and allowed rules.

## Choose the library and the question

```sh
lake exe alaya-check catalog
lake exe alaya-check --expressions catalog
lake exe alaya-check --expressions /tmp/alaya-proofs/simplify-sound.claim.json /tmp/alaya-proofs/simplify-sound.proof.json
```

The standard profile contains logic, natural numbers, integers, booleans
and lists. The second profile adds an [expression datatype](../Alaya/Examples/ExpressionModel.lean)
and [proved equations](../Alaya/Examples/Expressions.lean). Without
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
lake exe alaya-check /tmp/alaya-proofs/integer.claim.json /tmp/alaya-proofs/even.proof.json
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
`lake env .lake/build/bin/alaya-check` after building if your caller needs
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
  match ← validate Catalog.standard identityProblem proposal `identityChecked with
  | .error e => throwError "{repr e}"
  | .ok decl => Lean.addDecl decl

example : Claim.holds Alaya.Collections.lib identityProblem := identityChecked
example (P : Prop) (hp : P) : P := identityChecked Fin.elim0 P hp
```

`validate` checks a declaration in a disposable kernel environment.
`Lean.addDecl` installs it under the requested fresh name in your current
environment. `candidate` prepares an unchecked declaration and is useful
for timing or inspection.

For a complete file-based example see [ModelReplay.lean](../AlayaTest/ModelReplay.lean).
Lean quotes its own claim, reads a saved certificate, proves a native
theorem and exposes it as a rule for another proof. Run
`lake build AlayaTest.ModelReplay` without installing Rust. Changing the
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
