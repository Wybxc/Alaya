# Check a proof from another process

You need a Lean checkout of Alaya, a **claim you have chosen**, and a
**certificate** from a proof producer. Choose the library you intend to use
before accepting any files. The producer can be offline during checking.

## Choose the library and the question

The [Rust API](rust.md) can emit a claim and a proof independently.
The verifier must retain the claim, including its allowed rules, and
read the submitted certificate against that claim. When a dependency
changes, check that the catalog still assigns the intended type and
meaning to every symbol. See the [wire format](protocol.md).

[ModelReplay](../tests/lean/AlayaTest/ModelReplay.lean) checks a certificate
from disk against a Lean statement and makes its result available as a
theorem. Run `lake -d tests build AlayaTest.ModelReplay` to replay it.
For whole modules, `cargo alaya` performs the same separation of claim,
proof and library when it invokes the chosen Lean host.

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
