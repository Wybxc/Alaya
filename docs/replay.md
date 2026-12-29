# Check one exact theorem reference

For scoped derivations, theorem instantiation, rewriting and independent
JSON files, see [Check a proof from another process](proofs.md). Use the
smaller interface below when both endpoints already have access to Lean
objects and the proposal only selects an existing fact.

Give `replay` the facts you allow, the target you want proved, and a
certificate from the client. Success returns `Evidence I target`. Its
`statement` is a closed typed proposition, `faithful` identifies its erasure
with the requested target, and `proof` proves that proposition under `I`.

## Verify a theorem reference

```lean
import Alaya

open Alaya

def truth : Fact HOL.lib.interp where
  id := "truth"
  params := 0
  statement := readTerm HOL.lib.sig 0 [] (.const "True") .prop rfl
  proof _ := True.intro

def target : Raw := .const "True"
def certificate : Certificate := .useFact "truth"
#guard (replay [truth] target certificate).toOption.isSome

def other : Raw := .app (.app (.const "And") target) target
#guard (match replay [truth] other certificate with
  | .error .targetMismatch => true
  | _ => false)
```

Here the caller fixes `I` by declaring `truth : Fact HOL.lib.interp`.
Lean infers `I` from the list `[truth]` when you call `replay`. All facts
in that list must use the same [interpretation](libraries.md#where-do-constants-get-their-meaning).
The certificate contains just the ID `"truth"`. It cannot set the meaning
of `"True"` or introduce a new fact.

The second proposition is true as well. Replay rejects the reference because
the registered statement is a different expression. Each call checks one
target, independently of other calls. The client handles search, scheduling
and any outstanding obligations. See the [client example](../tests/lean/AlayaTest/Client.lean).

## Diagnose rejection

| Error | What to check |
| --- | --- |
| `unknownFact` | Include the fact in the list passed to replay. |
| `conflict` | Give each fact a unique ID and check the signature for duplicate declarations. |
| `mismatch` | Supply a proposition. An expression of type `Bool` or `Nat` needs a predicate. |
| `targetMismatch` | Compare the erasure of the registered statement with the exact target. |
| `arity` | Check type arguments on constants and the number of type parameters on the fact. |

`Fact.matches` compares syntax only. Use `replay` when the result needs to
include a proof. `Alaya.Certificate` supports a single exact reference to
a closed fact with zero type parameters. `Alaya.Proof.Certificate` carries
a full derivation.

A `Fact` itself can quantify over type parameters. Its `proof` field takes
a type assignment. The [append example](../tests/lean/AlayaTest/Math/Lists.lean)
specializes one theorem to both natural numbers and booleans.
