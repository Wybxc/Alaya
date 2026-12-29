# Quote and unquote expressions

Choose the operation by the result you need.

| Operation | Input | Output |
| --- | --- | --- |
| `quote%` | A closed Lean expression | A checked fragment of syntax, returned as `Raw` |
| `unquote%` | A closed `Raw` expression | A generated Lean expression with its native type |
| `denote` | A typed term, an interpretation and environments | A Lean value or proposition |
| `Correspondence` | A raw input and a proposed Lean meaning | Evidence of exact erasure and equality of meanings |

The two notations use `Prelude.lib` by default. Give a library explicitly
with `quote%[lib]` and `unquote%[lib]`. The library selects the mapping
between declaration IDs and Lean names. Quotation resolves a native name
to a unique registered ID. Unquotation looks up the ID in the other
direction.

## Check a predicate against its source

```lean
import Alaya

open Alaya

def predicate : Raw := quote%[Arithmetic.lib] (fun n : Nat => n + 0 = n)
def generated : Nat → Prop := unquote%[Arithmetic.lib] predicate

def agreement : ClosedCorrespondence Arithmetic.lib.interp predicate
    (Arithmetic.nat ⇒ᵀ .prop) generated :=
  Correspondence.ofCheck rfl rfl

example (n : Nat) : generated n := Nat.add_zero n
```

`agreement.faithful` links the typed term to `predicate`.
`agreement.denotes` links the meaning of that same term to `generated`.
When definitional equality is insufficient, pass an explicit proof as the
second argument to `Correspondence.ofCheck`.

For open terms, use `Correspondence I η ρ input ty value`. The type assignment
`η` supplies the type parameters and the environment `ρ` supplies the free
variables. If you already have a successful result from `check`, use
`Correspondence.ofChecked`.

## Understand the limits

- Both notations require a closed expression and a library that Lean can
  evaluate during elaboration. A lambda may bind variables locally.
- Quotation handles registered constants, applications, nondependent
  functions, lets and the supported logical forms. Type parameters of
  registered constants must precede value arguments.
- A natural number literal becomes applications of the registered zero and
  successor symbols. A round trip can therefore change the printed syntax.
  The quotation limit is 4096 successors.
- Foreign or ambiguous native names cause elaboration errors. For a function
  [defined by its IR body](functions.md), unfold it before unquoting. An
  IR definition has no native binding of its own.
- Checking the generated expression's type cannot distinguish two different
  operations of that type. Prove a correspondence to exclude that error.

The [arithmetic examples](../validation/lean/Validation/Math/Arithmetic.lean) include a
predicate for even numbers and a proof that replacing two with three gives
the wrong predicate.
