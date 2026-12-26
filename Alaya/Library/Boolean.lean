import Alaya.Library.HOL

/-! The boolean type and its two values. -/

namespace Alaya.Booleans

def boolD : TypeDecl := ⟨"Bool", 0, "Bool"⟩
def types : TypeSig := [boolD]
def model : TypeInterp types := fun _ _ => Bool

def bool {n : Nat} : Ty types n := .con ⟨boolD, by simp [types]⟩ Fin.elim0

def entries : List (Entry model) := [
  ⟨⟨"Bool.true", "true", "Bool.true", 0, bool⟩, fun _ => true⟩,
  ⟨⟨"Bool.false", "false", "Bool.false", 0, bool⟩, fun _ => false⟩
]

def lib : Library model := ⟨HOL.entries model ++ entries⟩

end Alaya.Booleans
