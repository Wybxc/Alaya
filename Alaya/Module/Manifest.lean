import Alaya.Syntax.Signature
import Alaya.Typing.Error

/-! Public descriptions of declarations, independent of their implementations. -/

namespace Alaya

/-- A constant description whose argument and result types use raw syntax. -/
structure Descriptor where
  id : Id
  name : String
  native : String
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

/-- Each ID must select a unique declaration in a concrete signature. A manifest
may repeat an identical request, but a signature must have unambiguous keys. -/
def Signature.validateIds (s : Signature) : Result Unit := do
  for ids in [s.types.map TypeDecl.id, s.consts.map Decl.id] do
    let mut seen := Std.HashSet.emptyWithCapacity
    for id in ids do
      if seen.contains id then throw (.conflict id)
      seen := seen.insert id

end Alaya
