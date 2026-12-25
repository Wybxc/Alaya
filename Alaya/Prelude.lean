import Alaya.Registry

/-! One small, replaceable signature. Nothing in the calculus knows these IDs. -/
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

def allP (A : Type) (p : A → Prop) : Prop := ∀ x, p x
def exP (A : Type) (p : A → Prop) : Prop := ∃ x, p x
def eqP (A : Type) (x y : A) : Prop := x = y
def impP (p q : Prop) : Prop := p → q
def evenB (n : Nat) : Bool := n % 2 == 0

def logic : List (Entry model) := [
  ⟨⟨"Forall", "forall", "Alaya.Prelude.allP", 1, (.param 0 ⇒ᵀ .prop) ⇒ᵀ .prop⟩,
    fun η => allP (η 0)⟩,
  ⟨⟨"Exists", "exists", "Alaya.Prelude.exP", 1, (.param 0 ⇒ᵀ .prop) ⇒ᵀ .prop⟩,
    fun η => exP (η 0)⟩,
  ⟨⟨"Eq", "eq", "Alaya.Prelude.eqP", 1, .param 0 ⇒ᵀ .param 0 ⇒ᵀ .prop⟩,
    fun η => eqP (η 0)⟩,
  ⟨⟨"True", "true", "True", 0, .prop⟩, fun _ => True⟩,
  ⟨⟨"And", "and", "And", 0, .prop ⇒ᵀ .prop ⇒ᵀ .prop⟩, fun _ => And⟩,
  ⟨⟨"Imp", "implies", "Alaya.Prelude.impP", 0, .prop ⇒ᵀ .prop ⇒ᵀ .prop⟩, fun _ => impP⟩
]

def arith : List (Entry model) := [
  ⟨⟨"Nat.zero", "zero", "Nat.zero", 0, nat⟩, fun _ => Nat.zero⟩,
  ⟨⟨"Nat.succ", "succ", "Nat.succ", 0, nat ⇒ᵀ nat⟩, fun _ => Nat.succ⟩,
  ⟨⟨"Nat.add", "add", "Nat.add", 0, nat ⇒ᵀ nat ⇒ᵀ nat⟩, fun _ => Nat.add⟩,
  ⟨⟨"Nat.mul", "mul", "Nat.mul", 0, nat ⇒ᵀ nat ⇒ᵀ nat⟩, fun _ => Nat.mul⟩,
  ⟨⟨"Nat.evenB", "evenB", "Alaya.Prelude.evenB", 0, nat ⇒ᵀ bool⟩, fun _ => evenB⟩
]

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

def base : Library model := ⟨logic⟩
def arithmetic : Library model := ⟨logic ++ arith⟩
def sequences : Library model := ⟨logic ++ lists⟩
def lib : Library model := ⟨logic ++ arith ++ lists⟩
abbrev sig := lib.sig
abbrev I := lib.interp

end Alaya.Prelude
