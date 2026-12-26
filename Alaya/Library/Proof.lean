import Alaya.Library.Integer
import Alaya.Proof.Kernel.Problem
import Lean.Expr

/-! An explicit rule catalog for the standalone verifier. The client sees the
object-language schemas, and can only reference the subset the caller allows. -/

namespace Alaya.Proof

namespace Catalog

theorem listInduction (A : Type) (P : List A → Prop) (nil : P [])
    (step : ∀ x xs, P xs → P (x :: xs)) : ∀ xs, P xs :=
  List.rec (motive := P) nil step

private def imp (p q : Raw) := binary "Imp" p q

private def N := RawTy.con "Nat"
private def Z := RawTy.con "Int"
private def A := RawTy.param 0
private def L := RawTy.con "List" [A]

private def bin (name : Id) (x y : Raw) (ts : List RawTy := []) : Raw :=
  .app (.app (.const name ts) x) y
private def append (l r : Raw) := bin "List.append" l r [A]
private def cons (x xs : Raw) := bin "List.cons" x xs [A]
private def nil := Raw.const "List.nil" [A]
private def v := Raw.var
private def zero := Raw.const "Nat.zero"

private def inductionSchema : Raw :=
  let base := Raw.app (v 0) nil
  let step := all A (all L (imp (.app (v 2) (v 0)) (.app (v 2) (cons (v 1) (v 0)))))
  let result := all L (.app (v 1) (v 0))
  all (.arr L .prop) (imp base (imp step result))

def rules : List Rule := [
  ⟨"List.induction", 1, inductionSchema, ``listInduction⟩,
  ⟨"True.intro", 0, .const "True", ``True.intro⟩,
  ⟨"Nat.add_zero", 0, all N (equality N (bin "Nat.add" (v 0) zero) (v 0)), ``Nat.add_zero⟩,
  ⟨"Nat.zero_add", 0, all N (equality N (bin "Nat.add" zero (v 0)) (v 0)), ``Nat.zero_add⟩,
  ⟨"Nat.add_comm", 0, all N (all N (equality N
    (bin "Nat.add" (v 1) (v 0)) (bin "Nat.add" (v 0) (v 1)))), ``Nat.add_comm⟩,
  ⟨"Int.add_zero", 0, all Z (equality Z
    (bin "Int.add" (v 0) (.app (.const "Int.ofNat") zero)) (v 0)), ``Int.add_zero⟩,
  ⟨"List.nil_append", 1, all L (equality L (append nil (v 0)) (v 0)), ``List.nil_append⟩,
  ⟨"List.cons_append", 1, all A (all L (all L (equality L
    (append (cons (v 2) (v 1)) (v 0)) (cons (v 2) (append (v 1) (v 0)))))),
    ``List.cons_append⟩,
  ⟨"List.append_assoc", 1, all L (all L (all L (equality L
    (append (append (v 2) (v 1)) (v 0)) (append (v 2) (append (v 1) (v 0)))))),
    ``List.append_assoc⟩
]

def standard : Environment :=
  ⟨Integers.types, Integers.model, Integers.lib, ``Integers.lib, rules⟩

end Catalog
end Alaya.Proof
