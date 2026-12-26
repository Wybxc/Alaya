import Alaya.Library.HOL

/-! Polymorphic list operations and boolean constants. -/

namespace Alaya.Prelude

def lists : List (Entry model) := [
  ⟨⟨"List.map", "map", "List.map", 2,
      (.param 0 ⇒ᵀ .param 1) ⇒ᵀ list (.param 0) ⇒ᵀ list (.param 1)⟩,
    fun η => @List.map (η 0) (η 1)⟩,
  ⟨⟨"List.append", "append", "List.append", 1,
      list (.param 0) ⇒ᵀ list (.param 0) ⇒ᵀ list (.param 0)⟩,
    fun η => @List.append (η 0)⟩,
  ⟨⟨"List.nil", "nil", "List.nil", 1, list (.param 0)⟩, fun η => @List.nil (η 0)⟩,
  ⟨⟨"List.cons", "cons", "List.cons", 1, .param 0 ⇒ᵀ list (.param 0) ⇒ᵀ list (.param 0)⟩,
    fun η => @List.cons (η 0)⟩,
  ⟨⟨"Bool.true", "true", "Bool.true", 0, bool⟩, fun _ => true⟩,
  ⟨⟨"Bool.false", "false", "Bool.false", 0, bool⟩, fun _ => false⟩
]

def sequences : Library model := ⟨logic ++ lists⟩

end Alaya.Prelude
