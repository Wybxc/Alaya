import Alaya.Syntax.Signature
import Alaya.Typing.Error

/-! Public descriptions of declarations, independent of their implementations. -/

namespace Alaya

/-- A constant description whose argument and result types use raw syntax. -/
structure Descriptor where
  id : Id
  name : String
  native : Option String
  params : Nat
  body : RawTy
  deriving Repr, BEq, DecidableEq

def Decl.describe {S : TypeSig} (d : Decl S) : Descriptor :=
  ⟨d.id, d.name, d.native, d.scheme.params, d.scheme.body.erase⟩

/-- A list of requested type constructors and constants. -/
structure Manifest where
  types : List TypeDecl := []
  consts : List Descriptor := []
  deriving Repr, BEq, DecidableEq

/-- Export the signature without its membership proofs. -/
def Signature.manifest (s : Signature) : Manifest := ⟨s.types, s.consts.map Decl.describe⟩

private def insertUnique {α : Type} [DecidableEq α] (key : α → Id)
    (xs : List α) (x : α) : Result (List α) := do
  match xs.find? (fun y => key y == key x) with
  | none => return xs ++ [x]
  | some y => if x = y then return xs else throw (.conflict (key x))

/-- Combine identical requests and reject conflicting uses of an ID on either side. -/
def Manifest.merge (a b : Manifest) : Result Manifest := do
  let ts ← (a.types ++ b.types).foldlM (insertUnique TypeDecl.id) []
  let cs ← (a.consts ++ b.consts).foldlM (insertUnique Descriptor.id) []
  return ⟨ts, cs⟩

private def validateIdList (ids seen : List Id) : Result Unit := do
  let mut seen := seen
  for id in ids do
    if seen.contains id then throw (.conflict id)
    seen := id :: seen

/-- Each ID must select a unique declaration in a concrete signature. A manifest
may repeat an identical request, but a signature must have unambiguous keys. -/
def Signature.validateIds (s : Signature) : Result Unit := do
  validateIdList (s.types.map TypeDecl.id) []
  validateIdList (s.consts.map Decl.id) []

private theorem validateIdList_nodup {ids seen : List Id} (h : validateIdList ids seen = .ok ()) :
    ids.Nodup ∧ ∀ x ∈ ids, x ∉ seen := by
  induction ids generalizing seen with
  | nil => simp
  | cons a ids ih =>
    simp only [validateIdList, List.forIn_cons] at h
    split at h
    · contradiction
    · rename_i ha
      have ⟨nd, fresh⟩ := ih (seen := a :: seen) h
      refine ⟨List.nodup_cons.mpr ⟨fun mem => fresh a mem (by simp), nd⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact fun mem => ha (List.contains_iff_mem.mpr mem)
      · exact fun mem => fresh x hx (List.mem_cons_of_mem a mem)

/-- Successful validation gives unique type and constant IDs in their respective tables. -/
theorem Signature.nodup_of_validateIds {s : Signature}
    (ok : s.validateIds = .ok ()) :
    (s.types.map TypeDecl.id).Nodup ∧ (s.consts.map Decl.id).Nodup := by
  unfold validateIds at ok
  cases h : validateIdList (s.types.map TypeDecl.id) [] <;> rw [h] at ok
  · contradiction
  · exact ⟨(validateIdList_nodup h).1, (validateIdList_nodup (seen := []) ok).1⟩

end Alaya
