import Alaya.Library.HOL
import Alaya.Spec.Eliminator

/-! The boolean type and its two values. -/

namespace Alaya.Booleans

def boolD : TypeDecl := ⟨"Bool", 0, "Bool"⟩
def types : TypeSig := [boolD]
def model : TypeInterp types := fun _ _ => Bool

def bool {n : Nat} : Ty types n := .con ⟨boolD, by simp [types]⟩ Fin.elim0

/-- The branch order matches `casesView`, with the scrutinee last. -/
def choose (A : Type) (yes no : A) (condition : Bool) : A :=
  if condition then yes else no

def casesView : Eliminator where
  typeId := "Bool"
  constructors := ["Bool.true", "Bool.false"]
  operator := "Bool.cases"
  kind := .cases

def entries : List (Entry model) := [
  ⟨⟨"Bool.true", "true", "Bool.true", 0, bool⟩, fun _ => true⟩,
  ⟨⟨"Bool.false", "false", "Bool.false", 0, bool⟩, fun _ => false⟩,
  ⟨⟨"Bool.cases", "cases", "Alaya.Booleans.choose", 1,
      .param 0 ⇒ᵀ .param 0 ⇒ᵀ bool ⇒ᵀ .param 0⟩,
    fun η => choose (η 0)⟩
]

def lib : Library model := ⟨HOL.entries model ++ entries⟩

end Alaya.Booleans
