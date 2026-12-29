import Validation.Runtime.Law

/-! Constructor equations for the smart addition experiment. Neither rule
mentions evaluation. The caller must justify both the zero test and the sum. -/
namespace Svr.Owned.Smart
open Alaya Alaya.Proof Validation.Math.Expressions Alaya.Language
open Validation.Math.Expressions.Expr

theorem drop_zero (x : Expr) :
    smartAdd x (const (Int.ofNat 0)) = x := rfl

theorem keep_add (x y : Expr) (h : y = const (Int.ofNat 0) → False) :
    smartAdd x y = add x y := by
  unfold smartAdd
  split
  · exact (h rfl).elim
  · rfl

def equations : List Rule := [
  rule%[Validation.Math.library] "Expr.drop_zero" drop_zero,
  rule%[Validation.Math.library] "Expr.keep_add" keep_add
]

def available : List String := [
  "proof.if", "proof.cut", "Eq.trans", "Int.add_zero",
  "Expr.eval_const", "Expr.eval_add", "Expr.induction"
]

def base := Validation.Math.profile.filterRules available.contains

def profile : Basis :=
  {base with env := {base.env with rules := equations ++ base.env.rules}}

theorem permitted (r : Rule) : r ∈ profile.env.rules ↔
    r ∈ equations ∨ (r ∈ Validation.Math.profile.env.rules ∧ r.id ∈ available) := by
  simp [profile, base, Basis.filtered_rules]

theorem no_shortcut (r : Rule) (hr : r ∈ profile.env.rules) :
    r.id ≠ "Expr.eval_smartAdd" := by
  rcases (permitted r).mp hr with eq | ⟨_, mem⟩
  · simp only [equations, List.mem_cons, List.not_mem_nil, or_false] at eq
    rcases eq with rfl | rfl <;> decide
  · intro same
    rw [same] at mem
    exact (by decide : "Expr.eval_smartAdd" ∉ available) mem

/-- A tree that takes the second arm can still evaluate to zero. -/
theorem other_can_be_zero (x : Expr) :
    var 0 ≠ const (Int.ofNat 0) ∧ smartAdd x (var 0) = add x (var 0) ∧
      eval (var 0) (fun _ => Int.ofNat 0) = Int.ofNat 0 := by
  refine ⟨?_, rfl, rfl⟩
  intro eq
  cases eq

run_meta Alaya.Language.audit [``other_can_be_zero, ``drop_zero, ``keep_add, ``permitted, ``no_shortcut]
#print axioms no_shortcut

end Svr.Owned.Smart
