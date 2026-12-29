# Write specification functions

Use `SpecFn` when the implementation of a pure function can be written in
Alaya. Use an [entry in a library](libraries.md) for an operation whose meaning
you supply directly in Lean.

## Define a function from existing operations

Suppose you want `double(x) = x + x`. The arithmetic library already
assigns a meaning to `Nat` and `Nat.add`. Supply the body once, using
`.var 0` for the argument `x`.

```lean
import Alaya

open Alaya

def doubleSpec : SpecFn where
  id := "double"
  args := [.con "Nat"]
  result := .con "Nat"
  body := .app (.app (.const "Nat.add") (.var 0)) (.var 0)

def base := Arithmetic.lib
def extended := base.define (doubleSpec.read base.sig)
def doubleTerm := readTerm extended.sig 0 [] (.const "double")
  (Arithmetic.nat ⇒ᵀ Arithmetic.nat)
def doubleValue : Nat → Nat := closed extended.interp doubleTerm

example : doubleValue = (fun x : Nat => x + x) := rfl
example : doubleValue 3 = 6 := rfl
```

The first example checks what the function means before you give it an
argument. The second applies it to `3`. Both use the same definition.
The Lean expression on the right of the first equality states what we
expect, and the proof checks that expectation.

`base.define` returns a new library. It interprets the checked body using
`base.interp` and records the resulting function under the fresh ID
`"double"`. The original `base` still has no such entry. Trying to define
another function called `"Nat.add"` in that library fails the freshness check.

## Interpret a declaration against chosen dependencies

Use `Library.interpret` when a consumer supplies the expected type and
an implementation supplies a list of mathematical definitions. For
example, the same checked postcondition can call a different observation
for each implementation of a trait.

```lean
def readDouble : Alaya.Result (Nat → Nat) :=
  base.interpret [] doubleSpec (Arithmetic.nat ⇒ᵀ Arithmetic.nat)
```

The library checks dependencies in order, adds the final declaration,
and checks its name at the requested monomorphic type. A missing member,
duplicate binding or wrong result type is an error. The [focused
test](../tests/lean/AlayaTest/Spec.lean) gives one caller two different definitions
of the same observation. This operation computes a mathematical meaning.
Connecting it to a runtime method still requires a separate proof.

## Define a function once and call it at different types

This identity function takes one type parameter and one value. The expression
`.param 0` refers to its type parameter. The expression `.var 0` refers to
the most recently bound value.

```lean
import Alaya

open Alaya

def identitySpec : SpecFn where
  id := "example.id"
  typeParams := 1
  args := [.param 0]
  result := .param 0
  body := .var 0

def checkedId := identitySpec.read Arithmetic.lib.sig
def library := Arithmetic.lib.define checkedId

def zero : Raw := .app (.const "example.id" [.con "Nat"]) (.const "Nat.zero")
def yes : Raw := .app (.const "example.id" [.con "Bool"]) (.const "Bool.true")

def term := readTerm library.sig 0 [] zero Arithmetic.nat
example : closed library.interp term = (0 : Nat) := rfl
#guard (typeOf library.sig yes).toOption == some (.con "Bool")

#guard (Arithmetic.lib.unfoldCall checkedId term).toOption.map
  (fun t => (t.normalize 1).term.erase) == some (.const "Nat.zero")
```

For runtime input, use `identitySpec.check Arithmetic.lib.sig` and handle
the `Result`. The checker rejects a reused ID, a type parameter outside its
scope, an unbound variable, or a body with the wrong result type. The
`read` helper asks Lean to establish success by computation.

Arguments are listed in source order. For a function of two arguments,
`.var 1` in its body is the first and `.var 0` is the second. The checker
turns the arguments into lambdas and checks the resulting term against the
declared function type.

## Control expansion

The body is checked in the original library. It can refer to earlier
definitions. Registering it with `Library.define` adds one symbol whose value
comes from interpreting that body. To keep a definition abstract, pass
clients just the extended library and the facts they may use.

`unfoldCall` takes the original library, the checked definition and a typed
call in the extended library. It specializes the type parameters, replaces
the head symbol, and checks the expansion at the caller's original type.
Beta reduction is a separate step. This separation lets you inspect the
expanded expression before reducing it.

Set `transparency := .opaque` to disable automatic expansion. A caller with
the definition can still request `unfoldCall` with `(explicit := true)`.
This is a reduction policy. It does not enforce access control.

Use [`Library.unfoldCall_sound`](../Alaya/Spec/Unfold.lean) to replace a
call by its expansion in a proof. Supply proofs that the original signature
passes `validateIds` and that `unfoldCall` returned the expanded term.
The two terms have the same denotation for every assignment of type
parameters and local variables. This also covers partial applications.
See the [example with a local variable](../tests/lean/AlayaTest/Spec.lean).

## Define a function by cases

An [`Eliminator`](../Alaya/Spec/Eliminator.lean) describes a registered
operation that takes one handler per constructor and the input value last.
The order of the branches in the source can differ from the handler order.

```lean
import Alaya

open Alaya

def toggle : Equations where
  id := "toggle"
  result := .con "Bool"
  branches := [
    ⟨"Bool.false", .const "Bool.true"⟩,
    ⟨"Bool.true",  .const "Bool.false"⟩
  ]

#guard (toggle.check Booleans.lib.sig Booleans.casesView).toOption.isSome
```

`Equations.lower` produces a `SpecFn` you can inspect. `Equations.check`
also checks the generated body and returns the source paired with its
checked definition. Every constructor listed in the adapter must have exactly
one branch. The library author is responsible for the meaning and order of
the registered handlers.

## Recurse over a tree

The [tree library](../examples/laws/lean/Laws/Math/Tree.lean) supplies a datatype, two
constructors and a fold. The [size equations](../tests/lean/AlayaTest/Math/Definitions.lean)
assign one to a leaf and one plus the sizes of the two children to a node.

```lean
import AlayaTest.Math.Definitions
import AlayaTest.Math.Inputs

open Alaya Laws.Math.Trees

#guard (sizeEquations.check sig foldView).toOption.isSome
#guard (sizeEquations.lower sig foldView).toOption.map SpecFn.body ==
  some (.app sizeIR (.var 0))

def leafCall : Raw := .app (.const "Tree.leaf" [Inputs.B]) (.const "Bool.true")
def sizeCall : Raw := .app (.const "Tree.size" [Inputs.B]) leafCall
#guard (match withSize with
  | .ok lib => (typeOf lib.sig sizeCall).toOption == some Inputs.N
  | .error _ => false)

example : size (.node (.leaf true) (.leaf false)) = 3 := by simp
```

`withSize` registers the checked definition in a new library. The original
library still has no symbol named `Tree.size`. The final example uses
the corresponding Lean function obtained by interpreting the fold.

In a fold branch, a recursive call on a direct child becomes a reference to
the result for that child. The type arguments must stay the same. Calling
the function on a newly built tree, returning a child in place of its result,
or omitting a branch is rejected. A cases operation instead passes the
original fields to its handlers.

These equations cover unary functions on a registered datatype with one
level of constructor patterns. Nested patterns, mutual recursion and general
recursion by a decreasing measure are outside this interface.
