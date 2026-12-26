import Alaya.Reflection.Elab
import Alaya.Reflection.Correspondence
import Alaya.Library.HOL
import Alaya.Library.Arithmetic
import Alaya.Library.List

/-! Use each library without importing the combined prelude. -/

namespace AlayaTest.Libraries
open Alaya

def identity : Raw := reify%[HOL.lib] (fun p : Prop => p)
example : identity = .lam .prop (.var 0) := rfl

def add : Raw := reify%[Arithmetic.lib] (fun n : Nat => n + 1)
def inc : Nat → Nat := native%[Arithmetic.lib] add
example : inc 3 = 4 := rfl

def checkedInc : ClosedCorrespondence Arithmetic.lib.interp add
    (Arithmetic.nat ⇒ᵀ Arithmetic.nat) inc :=
  Correspondence.ofCheck rfl rfl

def applyArg := reify%[Arithmetic.lib] (fun f : Nat → Nat => fun x => f x)
def applyArgNative : (Nat → Nat) → Nat → Nat := native%[Arithmetic.lib] applyArg
example : applyArgNative Nat.succ 4 = 5 := rfl

def implication := reify%[Arithmetic.lib] (∀ x : Nat, x = x → x = x)
def implicationNative : Prop := native%[Arithmetic.lib] implication
example : implicationNative := fun _ h => h

/-- An entirely different ID for the same native symbol. -/
def custom : Library TypeInterp.empty :=
  ⟨[⟨⟨"unit", "unit", "True", 0, .prop⟩, fun _ => True⟩]⟩

def truth := reify%[custom] True
example : truth = .const "unit" := rfl
def nativeTruth : Prop := native%[custom] truth
example : nativeTruth := True.intro

example : True := by
  fail_if_success let bad : Raw := reify%[HOL.lib] (Nat.succ 1)
  fail_if_success let bad : Raw := reify%[Lists.lib] (1 : Nat)
  fail_if_success let bad : Prop := native%[custom] (Raw.const "True")
  trivial

def duplicate : Library TypeInterp.empty := ⟨custom.entries ++ custom.entries⟩

def ambiguous : Library TypeInterp.empty :=
  ⟨⟨⟨"alsoUnit", "unit", "True", 0, .prop⟩, fun _ => True⟩ :: custom.entries⟩

example : True := by
  fail_if_success let bad : Raw := reify%[duplicate] True
  fail_if_success let bad : Raw := reify%[ambiguous] True
  trivial

end AlayaTest.Libraries
