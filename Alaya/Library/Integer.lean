import Alaya.Library.Prelude

/-! Mathematical integers for clients interpreting arithmetic expressions.
The default Prelude remains usable without this extension. -/

namespace Alaya.Integers

def intD : TypeDecl := ⟨"Int", 0, "Int"⟩
def types := intD :: Prelude.types
def model : TypeInterp types := Prelude.model.extend intD (fun _ => Int)
def int {n : Nat} : Ty types n := .con ⟨intD, by simp [types]⟩ Fin.elim0
def nat {n : Nat} : Ty types n := Prelude.nat.lift (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem compat : TypeCompatible (S := Prelude.types) (T := types)
    (List.subset_cons_of_subset _ (List.Subset.refl _)) Prelude.model model :=
  TypeInterp.extend_compatible _ _ (by decide)

def entries : List (Entry model) := [
  ⟨⟨"Int.ofNat", "ofNat", "Int.ofNat", 0, nat ⇒ᵀ int⟩, fun _ => Int.ofNat⟩,
  ⟨⟨"Int.negSucc", "negSucc", "Int.negSucc", 0, nat ⇒ᵀ int⟩, fun _ => Int.negSucc⟩,
  ⟨⟨"Int.add", "add", "Int.add", 0, int ⇒ᵀ int ⇒ᵀ int⟩, fun _ => Int.add⟩,
  ⟨⟨"Int.sub", "sub", "Int.sub", 0, int ⇒ᵀ int ⇒ᵀ int⟩, fun _ => Int.sub⟩,
  ⟨⟨"Int.mul", "mul", "Int.mul", 0, int ⇒ᵀ int ⇒ᵀ int⟩, fun _ => Int.mul⟩
]

def lib : Library model := ⟨entries ++ Prelude.lib.entries.map (Entry.lift compat)⟩

end Alaya.Integers
