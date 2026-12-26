import Alaya.Spec.Definition
import Alaya.Module.Local

/-! Store a checked body once and supply just its imports on each instantiation. -/

namespace Alaya

variable {S : TypeSig} {M : TypeInterp S}

/-- An open definition. No global registry or captured implementation is retained. -/
structure CheckedDefinition (S : TypeSig) where
  deps : List (Decl S)
  source : SpecFn
  checked : Definition ⟨S, deps⟩ source

/-- Explicit references to type constructors in the source signature and body.
The common type table also types the imported constants' schemes. -/
def SpecFn.typeIds (f : SpecFn) : IdSet := f.type.typeIds ∪ f.expression.typeIds

/-- Resolve only the constant IDs that occur in the body. Their canonical order
is independent of the order in which the registry was built. -/
def SpecFn.checkLocal (f : SpecFn) (r : ValidRegistry M) : Result (CheckedDefinition S) := do
  if (r.index.table[f.id]?).isSome then throw (.conflict f.id)
  let deps ← r.dependencies f.body.support
  let idx ← IdIndex.build Decl.id deps.val
  let resolver : Resolver ⟨S, deps.val⟩ := ⟨r.types.lookup, idx.lookup⟩
  if h : deps.val.any (fun d => d.id == f.id) = false then
    return ⟨deps.val, f, ← f.checkBody resolver h⟩
  else throw (.conflict f.id)

/-- Link and interpret the existing typed body. This captures a small snapshot
of the current implementations. It never reuses a closure from another snapshot. -/
def CheckedDefinition.instantiate (d : CheckedDefinition S) (r : ValidRegistry M) :
    Result (Entry M) := do
  let l ← r.link d.deps
  return d.checked.entry l.registry.interp

/-- A cached body evaluated over its linked dependencies has exactly the
meaning of the same typed body embedded in the entire current snapshot.
This includes functions, pointwise in every type instantiation. -/
theorem CheckedDefinition.linked_value (d : CheckedDefinition S) {r : ValidRegistry M}
    (link : r.Link d.deps) (η : TyEnv d.source.typeParams) :
    (d.checked.entry link.registry.interp).value η =
      denote r.interp η Env.empty (d.checked.term.promote link.subset) := by
  have h := denote_promote link.subset r.interp η d.checked.term
    (Env.empty (I := r.interp) (η := η))
    (Env.empty (I := restrict link.subset r.interp) (η := η)) (fun v => nomatch v)
  refine Eq.trans ?_ h.symm
  have agree (i j : Interpretation ⟨S, d.deps⟩) (same : i = j) :
      HEq (denote i η Env.empty d.checked.term) (denote j η Env.empty d.checked.term) := by
    cases same
    rfl
  exact eq_of_heq (agree _ _ link.agrees)

/-- Publish the newly instantiated entry without traversing any earlier bodies. -/
def ValidRegistry.install (r : ValidRegistry M) (d : CheckedDefinition S) :
    Result (ValidRegistry M) := do
  r.insert (← d.instantiate r)

/-- Check and install a new definition. Clients that cache bodies use
`SpecFn.checkLocal` and `ValidRegistry.install` separately. -/
def ValidRegistry.register (r : ValidRegistry M) (f : SpecFn) : Result (ValidRegistry M) :=
  match f.checkLocal r with
  | .error e => .error e
  | .ok d => r.install d

end Alaya
