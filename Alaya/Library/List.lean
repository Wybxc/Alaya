import Alaya.Library.HOL

/-! Polymorphic lists without any assumptions about the element type. -/

namespace Alaya.Lists

def listD : TypeDecl := ⟨"List", 1, "List"⟩
def types : TypeSig := [listD]
def model : TypeInterp types := TypeInterp.empty.extend listD (fun args => List (args ⟨0, by decide⟩))

def list {n : Nat} (a : Ty types n) : Ty types n :=
  .con ⟨listD, by simp [types]⟩ (tabulate _ (fun _ => a))

def entries : List (Entry model) := [
  ⟨⟨"List.map", "map", "List.map", 2,
      (.param 0 ⇒ᵀ .param 1) ⇒ᵀ list (.param 0) ⇒ᵀ list (.param 1)⟩,
    fun η => @List.map (η 0) (η 1)⟩,
  ⟨⟨"List.append", "append", "List.append", 1,
      list (.param 0) ⇒ᵀ list (.param 0) ⇒ᵀ list (.param 0)⟩,
    fun η => @List.append (η 0)⟩,
  ⟨⟨"List.nil", "nil", "List.nil", 1, list (.param 0)⟩, fun η => @List.nil (η 0)⟩,
  ⟨⟨"List.cons", "cons", "List.cons", 1, .param 0 ⇒ᵀ list (.param 0) ⇒ᵀ list (.param 0)⟩,
    fun η => @List.cons (η 0)⟩
]

def lib : Library model := ⟨HOL.entries model ++ entries⟩

end Alaya.Lists
