import Svr.Validation.Transform.Execute

namespace Svr.Substitution
open Alaya.Examples.Expressions Owned

private theorem combine (f : Expr → Expr → Expr) (a b : Expr) (l r n : Nat) :
    both f (if l ≤ n then .ok a else .error .exhausted)
      (if r ≤ n then .ok b else .error .exhausted) =
    if max l r + 1 ≤ n + 1 then .ok (f a b) else .error .exhausted := by
  by_cases hl : l ≤ n <;> by_cases hr : r ≤ n <;> simp [hl, hr, Nat.max_le, both]

theorem cloning (v : Expr) (n : Nat) :
    cloneAt n v = if height v ≤ n then .ok v else .error .exhausted := by
  induction v generalizing n with
  | const c | var c => cases n <;> rfl
  | add a b left right =>
    cases n with
    | zero => simp [height, cloneAt]
    | succ n => rw [cloneAt, left, right, combine, height]
  | mul a b left right =>
    cases n with
    | zero => simp [height, cloneAt]
    | succ n => rw [cloneAt, left, right, combine, height]

def replace (k : Nat) (v : Expr) (i : Nat) : Expr := if i = k then v else .var i

/-- Depth counts recursive transitions of the two tree visitors.
It does not try to predict the size of the native stack frame. -/
def depth (k : Nat) (v : Expr) : Expr → Nat
  | .const _ => 1
  | .var i => if i = k then height v + 1 else 1
  | .add x y | .mul x y => max (depth k v x) (depth k v y) + 1

theorem computes (k : Nat) (v e : Expr) (n : Nat) :
    execute code k v n e =
    if depth k v e ≤ n then .ok (e.subst (replace k v)) else .error .exhausted := by
  induction e generalizing n with
  | const c => cases n <;> rfl
  | var i =>
    cases n with
    | zero => by_cases h : i = k <;> simp [execute, depth, h]
    | succ n =>
      by_cases h : i = k <;>
        simp [execute, code, compareIndex, perform, cloning, depth, h, Expr.subst, replace]
  | add a b left right =>
    cases n with
    | zero => simp [execute, depth]
    | succ n => rw [onAdd, left, right, combine, depth, Expr.subst]
  | mul a b left right =>
    cases n with
    | zero => simp [execute, depth]
    | succ n => rw [onMul, left, right, combine, depth, Expr.subst]

theorem runs_iff (r : Request) (out : Expr) :
    Runs code r out ↔ r.input.subst (replace r.slot r.value) = out := by
  constructor
  · rintro ⟨n, h⟩
    rw [computes] at h
    split at h <;> cases h
    rfl
  · rintro rfl
    exact ⟨depth r.slot r.value r.input, by rw [computes, ite_eq_left (Nat.le_refl _)]⟩

theorem total (r : Request) : ∃ out, Runs code r out :=
  ⟨_, (runs_iff r _).mpr rfl⟩

theorem deterministic (r : Request) {a b : Expr} (ha : Runs code r a) (hb : Runs code r b) :
    a = b := ((runs_iff _ _).mp ha).symm.trans ((runs_iff _ _).mp hb)

theorem valid_result (k : Nat) {v e : Expr} (hv : Valid v) (he : Valid e) :
    Valid (e.subst (replace k v)) := by
  induction e with
  | const => exact he
  | var i =>
    rw [Expr.subst, replace]
    split
    · exact hv
    · exact he
  | add _ _ l r | mul _ _ l r => exact ⟨l he.1, r he.2⟩

theorem wrong_guard :
    Runs {code with test := .ne} ⟨.var 0, 0, .const 7⟩ (.var 0) ∧
    (Expr.var 0).eval (fun _ => 0) ≠ (Expr.const 7).eval (fun _ => 0) :=
  ⟨⟨1, rfl⟩, by decide⟩

run_meta Alaya.Language.audit [``cloning, ``computes, ``runs_iff, ``total, ``deterministic,
  ``valid_result, ``wrong_guard]

end Svr.Substitution
