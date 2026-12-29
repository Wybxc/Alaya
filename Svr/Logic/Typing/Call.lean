import Svr.Logic.Memory.Frame

/-! An interface describes only the fields actually passed to the
function. The stack reservation is separate from their ownership. -/
namespace Svr.Logic.Memory
open Svr.Semantics Radium

def Piece.stack (P : Heap → Prop) := single (.stack P (fun _ => True))
def Piece.bundle (P : Heap → Prop) (xs : Fields) (vs : List Int) :=
  (stack P).join (fields xs vs)

variable {xs : Fields} {vs : List Int} {h : Heap} {P : Heap → Prop}

theorem Piece.stack_disjoint : (stack P).disjoint (fields xs vs) := by
  induction xs generalizing vs with
  | nil => cases vs <;> simp [disjoint,fields,unit]
  | cons x xs ih =>
    cases vs with
    | nil => simp [disjoint,fields]
    | cons => exact disjoint_join.mpr ⟨disjoint_single.mpr (single_allows.mpr trivial),ih⟩

theorem Piece.valid_bundle :
    Valid h (bundle P xs vs) ↔ P h ∧ Ready h xs ∧ loadFields h xs = some vs := by
  rw [bundle,valid_join,valid_fields]
  rw [and_iff_left stack_disjoint,stack,valid_single]
  rfl

theorem Piece.client : (bundle P xs vs).allows (.authority h) :=
  join_allows.mpr ⟨single_allows.mpr trivial,fields_allow_authority⟩

theorem Piece.bundle_allows {a : Asset} (len : xs.length = vs.length) :
    (bundle P xs vs).allows (.asset a) ↔ Outside xs a := by
  simp [bundle,stack,Claim.apart,fields_allow len]

/-- Only the external resources matter to a callee. This set includes
all allocation headers and all byte regions disjoint from its arguments. -/
def exterior (h : Heap) (xs : Fields) : Footprint :=
  fun a => a.holds h ∧ Outside xs a

theorem Piece.admits (len : xs.length = vs.length) (c : Claim)
    (allowed : (bundle P xs vs).allows c) (other : c.apart (.authority h)) :
    ∃ a, c = .asset a ∧ (a.holds h → exterior h xs a) := by
  cases c with
  | authority => exact False.elim other
  | stack => exact False.elim (single_allows.mp (join_allows.mp allowed).1)
  | asset a => exact ⟨a,rfl,fun ok => ⟨ok,(bundle_allows len).mp allowed⟩⟩

end Svr.Logic.Memory
