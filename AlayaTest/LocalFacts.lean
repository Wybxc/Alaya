import Alaya.Module.Local
import Alaya.Library.Arithmetic

namespace AlayaTest.LocalFacts
open Alaya

private def atom (name : Id) : Decl [] := ⟨name, name, none, 0, .prop⟩
def p : Entry TypeInterp.empty := ⟨atom "p", fun _ => True⟩
def q : Entry TypeInterp.empty := ⟨atom "q", fun _ => False⟩
def old := ValidRegistry.read (I := TypeInterp.empty) ⟨[p, q]⟩
def smaller := ValidRegistry.read (I := TypeInterp.empty) ⟨[p]⟩
def reordered := ValidRegistry.read (I := TypeInterp.empty) ⟨[q, p]⟩

def proved : Fact old.interp where
  id := "proved"
  params := 0
  statement := readTerm old.sig 0 [] (.const "p") .prop rfl
  proof _ := True.intro

def saved := (proved.localize old).toOption.get (by rfl)
example : saved.deps = [atom "p"] := rfl

def smallerLink := (smaller.link saved.deps).toOption.get (by rfl)
def reorderedLink := (reordered.link saved.deps).toOption.get (by rfl)

def withoutQ : Fact smaller.interp := saved.promote smallerLink (.refl _ _)
def afterReorder : Fact reordered.interp := saved.promote reorderedLink (.refl _ _)
example : afterReorder.statement.erase = proved.statement.erase := rfl
example : withoutQ.statement.erase = proved.statement.erase := rfl

section Refactor

open Arithmetic

/-- A downstream consumer of a function whose implementation may change. -/
def scale (f : Nat → Nat) := fun x => f x * 2
def contract (g : Nat → Nat) : Prop := ∀ x, g x = (x + 1) * 2

def view (g : Nat → Nat) : Library model := ⟨[
  ⟨⟨"g", "g", none, 0, nat ⇒ᵀ nat⟩, fun _ => g⟩,
  ⟨⟨"contract", "contract", none, 0, (nat ⇒ᵀ nat) ⇒ᵀ .prop⟩, fun _ => contract⟩]⟩

def original := scale (fun x => x + 1)
def refactored := scale (fun x => 1 + x)

def previous : Fact (view original).interp where
  id := "contract.g"
  params := 0
  statement := readTerm (view original).sig 0 [] (.app (.const "contract") (.const "g")) .prop rfl
  proof _ := fun _ => rfl

theorem agrees {g g' : Nat → Nat} (h : g = g') (D : IdSet) :
    AgreeOn (view g).interp (view g').interp D := by
  cases h
  exact .refl _ _

theorem same : original = refactored :=
  congrArg scale (funext fun x => Nat.add_comm x 1)

def reused : Fact (view refactored).interp := previous.transport (agrees same _)

/-- The exact same IDs and types with a different implementation cannot be linked
as if nothing changed. The old fact would entail 4 = 2 at zero. -/
example : ¬AgreeOn (view original).interp (view (scale (fun x => x + 2))).interp
    previous.statement.support := by
  intro h
  have impossible : (4 : Nat) = 2 := (previous.transport h).proof Fin.elim0 0
  contradiction

end Refactor
end AlayaTest.LocalFacts
