import Alaya.Library.Integer

/-! Additional bindings used by the standalone mathematical catalog.
The smaller Prelude and Integer libraries remain available independently. -/
namespace Alaya.Collections
open Integers

def bool {n : Nat} : Ty types n :=
  Prelude.bool.lift (List.subset_cons_of_subset _ (List.Subset.refl _))

def list {n : Nat} (a : Ty types n) : Ty types n :=
  .con ⟨Lists.listD, by simp [types, Prelude.types]⟩ (tabulate _ (fun _ => a))

def extra : List (Entry model) := [
  ⟨⟨"List.reverse", "reverse", "List.reverse", 1,
    list (.param 0) ⇒ᵀ list (.param 0)⟩, fun η => @List.reverse (η 0)⟩,
  ⟨⟨"List.filter", "filter", "List.filter", 1,
    (.param 0 ⇒ᵀ bool) ⇒ᵀ list (.param 0) ⇒ᵀ list (.param 0)⟩, fun η => @List.filter (η 0)⟩,
  ⟨⟨"List.length", "length", "List.length", 1,
    list (.param 0) ⇒ᵀ nat⟩, fun η => @List.length (η 0)⟩,
  ⟨⟨"Nat.le", "le", "Nat.le", 0, nat ⇒ᵀ nat ⇒ᵀ .prop⟩, fun _ => Nat.le⟩,
  ⟨⟨"Nat.lt", "lt", "Nat.lt", 0, nat ⇒ᵀ nat ⇒ᵀ .prop⟩, fun _ => Nat.lt⟩,
  ⟨⟨"Int.le", "le", "Int.le", 0, int ⇒ᵀ int ⇒ᵀ .prop⟩, fun _ => Int.le⟩,
  ⟨⟨"Int.lt", "lt", "Int.lt", 0, int ⇒ᵀ int ⇒ᵀ .prop⟩, fun _ => Int.lt⟩
]

def lib : Library model := ⟨Integers.lib.entries ++ extra⟩
end Alaya.Collections
