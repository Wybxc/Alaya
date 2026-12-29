import Transforms.Runtime.Source

/-! Execution refines a separately declared Alaya function. Neither the
specification nor its proof is used by the interpreter. -/
namespace Transforms.Runtime
open Laws.Math.Expressions

/-- Left-to-right result of two fallible computations. -/
def both (combine : Expr → Expr → Expr) (first second : Result Expr) : Result Expr :=
  match first with
  | .error err => .error err
  | .ok a => match second with
    | .error err => .error err
    | .ok b => .ok (combine a b)

private theorem add_body (f : Expr → Result Expr) (a b : Expr) :
    exec f (boxes a b) simplify.add = both Expr.smartAdd (f a) (f b) := by
  simp [simplify, exec, load, take, boxes, put, both, Bind.bind, Except.bind,
    Pure.pure, Except.pure]
  cases f a with
  | error => rfl
  | ok x =>
    simp only [put, boxes, reduceCtorEq, ↓reduceIte]
    cases f b with
    | error => rfl
    | ok y =>
      cases y with
      | const n => cases n with
        | ofNat m => cases m <;> rfl
        | negSucc => rfl
      | _ => rfl

private theorem mul_body (f : Expr → Result Expr) (a b : Expr) :
    exec f (boxes a b) simplify.mul = both Expr.mul (f a) (f b) := by
  simp [simplify, exec, load, take, boxes, both, Bind.bind, Except.bind,
    Pure.pure, Except.pure]
  cases f a <;> simp [put, boxes] <;> cases f b <;> rfl

theorem run_add (n : Nat) (a b : Expr) :
    run simplify (n+1) (.add a b) =
      both Expr.smartAdd (run simplify n a) (run simplify n b) :=
  add_body _ a b

theorem run_mul (n : Nat) (a b : Expr) :
    run simplify (n+1) (.mul a b) =
      both Expr.mul (run simplify n a) (run simplify n b) :=
  mul_body _ a b

def height : Expr → Nat
  | .const _ | .var _ => 1
  | .add a b | .mul a b => max (height a) (height b) + 1

/-- Exact depth threshold, value and fault exclusion, for this implementation. -/
theorem computes (e : Expr) (n : Nat) :
    run simplify n e = if height e ≤ n then .ok e.simplify else .error .exhausted := by
  induction e generalizing n with
  | const c | var c => cases n <;> rfl
  | add a b left right =>
    cases n with
    | zero => simp [height, run]
    | succ n =>
      rw [run_add, left, right]
      by_cases ha : height a ≤ n <;> by_cases hb : height b ≤ n <;>
        simp [height, Nat.max_le, ha, hb, both, Expr.simplify]
  | mul a b left right =>
    cases n with
    | zero => simp [height, run]
    | succ n =>
      rw [run_mul, left, right]
      by_cases ha : height a ≤ n <;> by_cases hb : height b ≤ n <;>
        simp [height, Nat.max_le, ha, hb, both, Expr.simplify]

theorem runs_iff (e out : Expr) : Runs simplify e out ↔ e.simplify = out := by
  constructor
  · rintro ⟨n, h⟩
    rw [computes] at h
    split at h <;> cases h
    rfl
  · rintro rfl
    exact ⟨height e, by rw [computes, ite_eq_left (Nat.le_refl _)]⟩

theorem valid_result {e : Expr} (h : Valid e) : Valid e.simplify := by
  induction e with
  | const | var => exact h
  | mul _ _ left right => exact ⟨left h.1, right h.2⟩
  | add a b left right =>
    change Valid (Expr.smartAdd _ _)
    unfold Expr.smartAdd
    split
    · exact left h.1
    · exact ⟨left h.1, right h.2⟩

run_meta Alaya.Language.audit [``computes, ``runs_iff, ``valid_result]

end Transforms.Runtime
