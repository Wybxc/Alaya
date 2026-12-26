import Alaya.Semantics.Interpretation

/-! The shared type table for natural numbers, booleans and lists. -/

namespace Alaya.Prelude

def natD : TypeDecl := ⟨"Nat", 0, "Nat"⟩
def boolD : TypeDecl := ⟨"Bool", 0, "Bool"⟩
def listD : TypeDecl := ⟨"List", 1, "List"⟩
def types : TypeSig := [natD, boolD, listD]

def model : TypeInterp types := fun c =>
  if h : c.val = natD then fun _ => Nat
  else if h : c.val = boolD then fun _ => Bool
  else fun args => List (args ⟨0, by
    have hc := c.property
    simp [types] at hc
    rcases hc with hn | hb | hl
    · contradiction
    · contradiction
    · rw [hl]; decide⟩)

def nat {n : Nat} : Ty types n := .con ⟨natD, by simp [types]⟩ Fin.elim0
def bool {n : Nat} : Ty types n := .con ⟨boolD, by simp [types]⟩ Fin.elim0
def list {n : Nat} (a : Ty types n) : Ty types n :=
  .con ⟨listD, by simp [types]⟩ (tabulate _ (fun _ => a))

end Alaya.Prelude
