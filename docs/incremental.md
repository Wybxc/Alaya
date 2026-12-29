# Reuse definitions and proofs

Use `SpecFn.check` for a single bare signature. For repeated checks, validate a
library once with [`ValidRegistry.ofLibrary`](../Alaya/Module/ValidRegistry.lean).
Each snapshot keeps the entry list, declaration list and ordered indexes in
sync. Inserting a symbol shares the previous lists and untouched subtrees.
The [index invariant](../Alaya/Module/Index.lean) proves uniqueness and both
directions of membership.

## Keep a body across revisions

Save the result of `checkLocal` if you need to reuse a definition. It contains
the source and a typed body over just its direct constant references, ordered
by ID. All revisions here share a type table. `SpecFn.typeIds` reports the
explicit type constructors in the source.

```lean
import Alaya

open Alaya

def twice : SpecFn where
  id := "twice"
  args := [.con "Nat"]
  result := .con "Nat"
  body := .app (.app (.const "Nat.add") (.var 0)) (.var 0)

def verified : Result Bool :=
  match ValidRegistry.ofLibrary Arithmetic.lib with
  | .error e => .error e
  | .ok base => do
    let saved ← twice.checkLocal base
    match (base.register { twice with id := "unrelated" }).bind (·.install saved) with
    | .error e => throw e
    | .ok r =>
      let t ← r.resolver.checkAs 0 [] (.const "twice") (Arithmetic.nat ⇒ᵀ Arithmetic.nat)
      let fn : Nat → Nat := closed r.interp t.val
      return saved.deps.map Decl.id == ["Nat.add"] && fn 3 == 6

#guard verified.toOption == some true
```

Use `f.checkWith r` when you want a term over the full snapshot. For local
bodies, `r.register f` combines `checkLocal` and `install`. If a dependency
changes implementation, run `saved.instantiate r` or `r.install saved` against
the new registry. Each operation takes fresh implementations for the recorded
imports. A missing declaration or a changed scheme fails linking.

## Compare indexed and linear checking

[`ValidRegistry.resolver_eq_linear`](../Alaya/Module/ValidRegistry.lean)
proves equality of both lookup functions for every validated snapshot.
`check_eq_linear` and `checkAs_eq_linear` apply it to arbitrary inputs,
including malformed ones. They preserve the whole result, including any error.

[`CheckedDefinition.linked_value`](../Alaya/Spec/Local.lean) compares
evaluation over the selected dependencies with evaluation of the same typed
body promoted into the full current registry. It holds for every type
instantiation. A client that updates multiple files must still ensure that it
chooses current definitions and links them in dependency order.

## Keep a proof across revisions

`t.support` is the set of constant IDs occurring in a typed term. With a
fixed type interpretation, [`denote_congr`](../Alaya/Semantics/Locality.lean)
proves that agreeing on this set suffices to preserve the denotation of `t`.
This includes terms under binders and polymorphic constants. For an embedding
that changes the type table, use `CompatibleOn` and `denote_lift_on`.

- Use `fact.transport h` if the signature stays fixed. Supply agreement on
  the statement's support. `Definition.entry_congr` carries the same argument
  through a function body.
- Use `fact.localize r` to shrink a statement once. `Term.promote_narrow`
  proves that returning to the original signature recovers the original term.
  Keep the resulting [local fact](../Alaya/Module/Local.lean) until needed.
- Bind its declarations using `r.link saved.deps`. The link checks the
  interface. To promote the proof, `saved.promote link h` also requires a
  proof that the relevant values still agree. Equal IDs and types alone do
  not imply equal values. See the [examples](../tests/lean/AlayaTest/LocalFacts.lean).
- For repeated exact references, build a `FactIndex` for the chosen
  interpretation and use `replayWith`.

These operations reuse a Lean proof that is still available with all its
assumptions. Rebuilding the original proof script may require additional
lemmas. A cache hit by itself has no logical force.

## What the client tracks

The [example client](../tests/lean/AlayaTest/Incremental.lean) accepts topologically
ordered definitions over a fixed arithmetic library. It keeps a reverse
dependency graph, cached bodies and instantiated entries. Changing `f`
rechecks `f`, rebinds `g` and then `k`, and leaves an independent `h` alone.
A changed interface causes a fresh check at the point of use. Adding,
reordering or deleting unrelated declarations preserves the local results.
The client chooses when to search for equivalence proofs and how to store
artifacts.

## Measure the cost

Run both commands from the repository root.

```sh
lake -d benchmarks exe registrationBench
lake -d benchmarks env lean benchmarks/Bench/Kernel.lean
```

The [native workload](../benchmarks/Bench/Registration.lean) registers independent
identity functions. Compare medians after round zero. The bare path validates
all existing IDs at every step. The indexed path performs logarithmic
lookups and insertion for bounded-size functions and IDs. The local path
also extracts the direct imports and instantiates the checked body.
The [kernel workload](../benchmarks/Bench/Kernel.lean) checks definitional equality
between the computed count and a numeral. Kernel conversion has different
costs and can favor lists on small inputs. Neither benchmark measures proof
search or changes to a Rust source tree.
