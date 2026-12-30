import Alaya.Library.Boolean
import Alaya.Module.Linking

/-! Natural number operations and a boolean parity test. -/

namespace Alaya.Arithmetic

def natD : TypeDecl := ⟨"Nat", 0, "Nat"⟩
def types : TypeSig := natD :: Booleans.types
def model : TypeInterp types := Booleans.model.extend natD (fun _ => Nat)

def nat {n : Nat} : Ty types n := .con ⟨natD, by simp [types]⟩ Fin.elim0
def bool {n : Nat} : Ty types n := .con ⟨Booleans.boolD, by simp [types, Booleans.types]⟩ Fin.elim0

private theorem acceptsBool : TypeCompatible (S := Booleans.types) (T := types)
    (by simp [types]) Booleans.model model :=
  TypeInterp.extend_compatible (d := natD) Booleans.model (fun _ => Nat)
    (by decide)

def evenB (n : Nat) : Bool := n % 2 == 0

/-- Bijective base two uses the digits 1 and 2. Both expose a successor
without evaluating the entire prefix during definitional equality. -/
def twicePlusOne (n : Nat) : Nat := Nat.add (Nat.mul n 2) 1
def twicePlusTwo (n : Nat) : Nat := Nat.add (Nat.mul n 2) 2

def operations : List (Entry model) := [
  ⟨⟨"Nat.zero", "zero", "Nat.zero", 0, nat⟩, fun _ => Nat.zero⟩,
  ⟨⟨"Nat.succ", "succ", "Nat.succ", 0, nat ⇒ᵀ nat⟩, fun _ => Nat.succ⟩,
  ⟨⟨"Nat.add", "add", "Nat.add", 0, nat ⇒ᵀ nat ⇒ᵀ nat⟩, fun _ => Nat.add⟩,
  ⟨⟨"Nat.mul", "mul", "Nat.mul", 0, nat ⇒ᵀ nat ⇒ᵀ nat⟩, fun _ => Nat.mul⟩,
  ⟨⟨"Nat.evenB", "evenB", "Alaya.Arithmetic.evenB", 0, nat ⇒ᵀ bool⟩, fun _ => evenB⟩,
  ⟨⟨"Nat.twicePlusTwo", "twicePlusTwo", "Alaya.Arithmetic.twicePlusTwo", 0, nat ⇒ᵀ nat⟩, fun _ => twicePlusTwo⟩,
  ⟨⟨"Nat.twicePlusOne", "twicePlusOne", "Alaya.Arithmetic.twicePlusOne", 0, nat ⇒ᵀ nat⟩, fun _ => twicePlusOne⟩
]

def entries : List (Entry model) :=
  operations ++ Booleans.entries.map (Entry.lift acceptsBool)

def lib : Library model := ⟨HOL.entries model ++ entries⟩

end Alaya.Arithmetic
