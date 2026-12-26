import Alaya.Library.HOL

/-! Natural number operations and a boolean parity test. -/

namespace Alaya.Prelude

def evenB (n : Nat) : Bool := n % 2 == 0

def arith : List (Entry model) := [
  ⟨⟨"Nat.zero", "zero", "Nat.zero", 0, nat⟩, fun _ => Nat.zero⟩,
  ⟨⟨"Nat.succ", "succ", "Nat.succ", 0, nat ⇒ᵀ nat⟩, fun _ => Nat.succ⟩,
  ⟨⟨"Nat.add", "add", "Nat.add", 0, nat ⇒ᵀ nat ⇒ᵀ nat⟩, fun _ => Nat.add⟩,
  ⟨⟨"Nat.mul", "mul", "Nat.mul", 0, nat ⇒ᵀ nat ⇒ᵀ nat⟩, fun _ => Nat.mul⟩,
  ⟨⟨"Nat.evenB", "evenB", "Alaya.Prelude.evenB", 0, nat ⇒ᵀ bool⟩, fun _ => evenB⟩
]

def arithmetic : Library model := ⟨logic ++ arith⟩

end Alaya.Prelude
