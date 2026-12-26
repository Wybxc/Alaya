import Alaya.Module.Manifest
import Alaya.Semantics.Interpretation
import Alaya.Typing.Resolve

/-! Select implementations from a library by matching public declaration descriptions. -/

namespace Alaya

variable {S : TypeSig} {I : TypeInterp S}

/-- A declaration paired with a Lean implementation of its type scheme. -/
structure Entry (I : TypeInterp S) where
  decl : Decl S
  value : (η : TyEnv decl.scheme.params) → decl.scheme.body.interp I η

/-- A collection of entries sharing the same interpretation of type constructors. -/
structure Library (I : TypeInterp S) where
  entries : List (Entry I)

namespace Library

def sig (L : Library I) : Signature := ⟨S, L.entries.map Entry.decl⟩

def manifest (L : Library I) : Manifest := L.sig.manifest

private def select (es : List (Entry I)) (d : Decl S) (ok : d ∈ es.map Entry.decl) :
    (η : TyEnv d.scheme.params) → d.scheme.body.interp I η :=
  match es with
  | [] => False.elim (List.not_mem_nil ok)
  | e :: tail =>
    if h : d = e.decl then h.symm ▸ e.value
    else select tail d ((List.mem_cons.mp ok).resolve_left h)

/-- Interpret the signature using the implementations stored in this library. -/
def interp (L : Library I) : Interpretation L.sig where
  types := I
  value c := select L.entries c.val c.property

/-- A newly installed declaration selects its own implementation. -/
theorem value_head (L : Library I) (e : Entry I) :
    (Library.interp (I := I) ⟨e :: L.entries⟩).value ⟨e.decl, List.Mem.head _⟩ = e.value := by
  simp only [interp, select, ↓reduceDIte]
  rfl

/-- Adding a distinct declaration leaves an existing binding untouched. -/
theorem value_tail (L : Library I) (e : Entry I) (c : ConstKey L.sig) (hne : c.val ≠ e.decl) :
    (Library.interp (I := I) ⟨e :: L.entries⟩).value
      ⟨c.val, List.mem_cons_of_mem _ c.property⟩ = L.interp.value c := by
  simp only [interp, select]
  exact dite_eq_right hne

/-- A linked module uses the catalog's type universe. Term declarations form a
    checked subset. An exact native binding is required even at equal types. -/
def validate (catalog : Library I) (input : Manifest) : Result Manifest := do
  let validated ← input.merge {}
  catalog.sig.validateIds
  for ty in validated.types do
    let some expected := S.find? (fun t => t.id == ty.id) | throw (.unknownType ty.id)
    if ty ≠ expected then throw (.badNative ty.id)
  for t in S do
    if !(validated.types.any fun d => d.id == t.id) then throw (.unknownType t.id)
  for d in validated.consts do
    let some e := catalog.entries.find? (fun e => e.decl.id == d.id) |
      throw (.unknownConst d.id)
    if d ≠ e.decl.describe then throw (.badNative d.id)
    let _ ← d.body.check validated.types d.params
    pure ()
  return validated

/-- Select a sublibrary in request order, rejecting unknown or altered declarations. -/
def link (catalog : Library I) (input : Manifest) : Result (Library I) :=
  match catalog.validate input with
  | .error err => .error err
  | .ok m => .ok ⟨m.consts.filterMap fun d =>
      catalog.entries.find? (fun e => e.decl.id == d.id)⟩

end Library

end Alaya
