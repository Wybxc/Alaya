# Check and transform terms

Choose a representation based on what you know about the input.

| Representation | What you can rely on |
| --- | --- |
| `Raw` | A syntax tree. Identifiers, types and indices still need checking. |
| `Term s n Γ a` | A term of type `a` in signature `s`, with `n` type parameters and variables from `Γ`. |
| `Checked s n Γ input` | An inferred type and term together with `term.erase = input`. |

Use `typeOf` for the type of a closed expression. Use `check` when you need
the term or have a nonempty context. Use `checkAs` to require a particular
result type. Each returns an `Except` value, so you can handle failures without
providing a dummy term.

## Find a bad argument

```lean
import Alaya

open Alaya Alaya.Prelude

def bad : Raw := .app (.const "Nat.succ") (.const "Bool.true")

#guard (typeOf sig bad).toOption.isNone
#guard (match typeOf sig bad with
  | .error err => Wire.diagnostic err == "type: expected Nat, got Bool"
  | .ok _ => false)
```

The error reports the expected domain first. If a lookup fails, check that
you selected the right library and used the declaration ID. A polymorphic
constant such as `List.map` also needs both of its type arguments.

## Reduce under a binder

Variables count outwards from zero. In `fun x y => x`, the inner variable
`y` has index zero and `x` has index one. The following expression applies
the outer function to zero, leaving a function that ignores its argument.

```lean
import Alaya

open Alaya Alaya.Prelude

def n : RawTy := .con "Nat"
def keepFirst : Raw := .lam n (.lam n (.var 1))
def applied : Raw := .app keepFirst (.const "Nat.zero")
def checked := readTerm sig 0 [] applied (nat ⇒ᵀ nat)

#guard (match checked.normalize 0 with
  | .exhausted t => t.erase == applied
  | .normal _ => false)

#guard (match checked.normalize 1 with
  | .normal t => t.erase == .lam n (.const "Nat.zero")
  | .exhausted _ => false)

example : closed I checked (7 : Nat) = (0 : Nat) := rfl
```

`readTerm` is convenient for a known example. Its last argument is a proof
that checking succeeded, which Lean tries to supply by reduction. Use
`checkAs` when you receive the input at runtime.

`normalize` counts β-contractions, including under lambdas. On exhaustion,
pass the residual term to `normalize` with a new budget. Registered functions
such as `Nat.add` stay as constants during β-reduction. Use
[`unfoldCall`](functions.md) for a named IR definition and `denote` for
the meaning of a term under an interpretation.

For the executable reducer alone, import `Alaya.Transform.Reduction`.
[Soundness](../Alaya/Transform/Soundness.lean) connects it to
[strong normalization](../Alaya/Transform/Normalization.lean) and proves
that both possible results preserve denotation.

## Match without capturing a variable

A hole belongs to the caller's context. In the first example it can match
the function `Nat.succ`. In the second, the proposed solution would mention
a variable introduced inside the pattern.

```lean
import Alaya

open Alaya Alaya.Prelude

def n : RawTy := .con "Nat"
def pattern : Pattern := .lam n (.app (.hole 0) (.exactTerm (.var 0)))
def body : Raw := .lam n (.app (.const "Nat.succ") (.var 0))

#guard (match Pattern.run sig 0 [] [nat ⇒ᵀ nat] pattern body with
  | .ok m => Solutions.get m.solutions 0 == some (.const "Nat.succ")
  | .error _ => false)

#guard (match Pattern.run sig 0 [] [nat] (.lam n (.hole 0)) (.lam n (.var 0)) with
  | .error (.escapesBinder 0 1) => true
  | _ => false)
```

Successful matches carry a reconstruction proof. Repeated uses of one hole
must receive the same solution. For constructor branches in a specification
function, use [equations](functions.md#define-a-function-by-cases).
