# Build a library

A library connects symbols to Lean values. Pick the smallest starting point
that already supplies the types and operations you need.

| Import | Library | Type constructors | Operations |
| --- | --- | --- | --- |
| `Alaya.Library.HOL` | `HOL.lib` | None | Equality, quantifiers, truth, conjunction, implication |
| `Alaya.Library.Boolean` | `Booleans.lib` | `Bool` | Logic, boolean values and case analysis |
| `Alaya.Library.Arithmetic` | `Arithmetic.lib` | `Nat`, `Bool` | Logic, booleans, zero, successor, addition, multiplication and parity |
| `Alaya.Library.List` | `Lists.lib` | `List` | Logic, polymorphic constructors, map and append |
| `Alaya.Library.Prelude` | `Prelude.lib` | `Nat`, `Bool`, `List` | All of the above |

All the examples below use `open Alaya`. The structure `Library` lives in
[the registry](../Alaya/Module/Registry.lean). The modules under
[Library](../Alaya/Library/) supply ready-to-use instances.

## Register a native operation

Suppose a tool uses the ID `example.flip` for boolean negation. Give the
operation an object-language type and a Lean implementation.

```lean
import Alaya

open Alaya

def flipEntry : Entry Booleans.model where
  decl := ⟨"example.flip", "flip", "Bool.not", 0, Booleans.bool ⇒ᵀ Booleans.bool⟩
  value _ := Bool.not

def custom : Library Booleans.model := ⟨flipEntry :: Booleans.lib.entries⟩

def input : Raw := quote%[custom] (Bool.not true)
example : input = .app (.const "example.flip") (.const "Bool.true") := rfl

def term := readTerm custom.sig 0 [] input Booleans.bool
example : closed custom.interp term = false := rfl
```

The fields of the declaration are the stable ID, display name, optional
Lean binding, number of type parameters and type scheme. Display names may
repeat. Choose unique IDs in each table. Quotation also needs a unique
native binding for each symbol it translates.

The implementation is checked against the scheme. A native name is a hint
for quotation and code generation. To establish that the generated code
uses the intended meaning, [prove a correspondence](reflection.md).

## Combine requests from independent libraries

`lib.sig` lists the available declarations. `lib.interp` supplies their
meaning. `lib.manifest` exposes comparable descriptions of the declarations.

```lean
import Alaya

open Alaya

def joined : Result (Library Prelude.model) :=
  match Arithmetic.lib.manifest.merge Lists.lib.manifest with
  | .ok request => Prelude.lib.link request
  | .error err => .error err

#guard (joined.toOption.map (fun l => l.sig.consts.length)) ==
  some Prelude.sig.consts.length
```

`merge` coalesces identical requests and rejects conflicting uses of an ID.
`link` checks that the requested type table covers the catalog's type table
exactly, then selects a subset of its constants in request order. Changing
the binding of a requested constant fails validation even when the proposed
replacement has the same type. Implementations always come from the catalog.

## Add a type constructor

The [tree example](../Alaya/Examples/Tree.lean) illustrates the steps for an
inductive type defined in Lean.

1. Declare the constructor's ID and arity. `Tree` takes one type argument.
2. Use `TypeInterp.extend` to assign it the Lean family `fun A => Tree A`.
   The actual API supplies an indexed vector of type arguments.
3. Register constructors and an eliminator as typed entries. Lift previous
   entries into the extended table with `Entry.lift`.
4. Provide [computation laws and induction](../Alaya/Examples/TreeFacts.lean)
   as `Fact` values when clients need proofs.
5. Supply an [eliminator adapter](../Alaya/Examples/Definitions.lean) if
   clients should be able to define functions by equations.

## Carry a theorem to another library

With a shared type table, `Term.promote` and `Fact.promote` use an inclusion
of constant tables. The [module example](../Alaya/Examples/Modules.lean)
reuses the same arithmetic proof with two declaration orders.

When the type table also grows, an `Embedding` maps declarations into the
new signature. `Compatible` states that the target interpretation agrees
with the source on every mapped type and value. With those two arguments,
`Fact.lift` transports the original proof. Matching IDs alone cannot establish
compatibility.
