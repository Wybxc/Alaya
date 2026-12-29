import Alaya.Typing.Checker
import Alaya.Semantics.Substitution

namespace AlayaTest.Core
open Alaya

def s : Signature := ⟨[⟨"Nat", 0, "Nat"⟩], []⟩
def I : Interpretation s where
  types := fun _ _ => Nat
  value := fun c => False.elim (List.not_mem_nil c.property)
def N : Ty s.types 0 := .con ⟨⟨"Nat", 0, "Nat"⟩, by simp [s]⟩ Fin.elim0
def z : Term s 0 [N] N := .var .here
def body : Term s 0 [N, N] (N ⇒ᵀ N) := .lam (.var (.there .here))
def reduced := body.beta z

example : reduced.erase = .lam (.con "Nat") (.var 1) := rfl
example : denote I Fin.elim0 (Env.cons (I := I) (η := Fin.elim0) (a := N) Env.empty (7 : Nat)) reduced (9 : Nat) = (7 : Nat) := rfl
example : denote I Fin.elim0 (Env.cons (I := I) (η := Fin.elim0) (a := N) Env.empty (7 : Nat))
    (.app (.lam body) z) (9 : Nat) = (7 : Nat) := rfl
example : (check s 0 [N] (Term.app (.lam body) z).erase).toOption.isSome := rfl
example : typeOf s (.var 0) = .error (.unbound 0) := rfl
example : typeOf s (.lam (.con "Nat") (.app (.var 0) (.var 0))) =
    .error (.notFunction (.con "Nat")) := rfl
example : typeOf s (.lam (.con "Nat") (.var 0)) =
    .ok (.arr (.con "Nat") (.con "Nat")) := rfl
example : typeOf s (.lam (.param 0) (.var 0)) = .error (.typeParam 0 0) := rfl
example : typeOf s (.const "fake") = .error (.unknownConst "fake") := rfl
example : typeOf s (.lam (.con "Ghost") (.var 0)) = .error (.unknownType "Ghost") := rfl

end AlayaTest.Core
