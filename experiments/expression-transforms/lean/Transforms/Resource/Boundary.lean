import Svr.Logic.Symbolic.Interpretation
import Transforms.Runtime.Correct

/-! Project runtime theorems into proof programs. Runtime state and
observations enter the pure world only through a proved interface. -/
namespace Transforms.Resource
open Svr
open Svr.Logic Svr.Spec
open Laws.Math.Expressions

def twice (e : Expr) : Block Expr :=
  invoke Runtime.spec Runtime.callable e fun a =>
  invoke Runtime.spec Runtime.callable a ret

theorem twice_checked : Checks Runtime.spec twice := by
  intro e he
  unfold twice
  apply (wp_call _ _ _ _).mpr
  refine ⟨he, ?_⟩
  rintro a ⟨ha, ea⟩
  apply (wp_call _ _ _ _).mpr
  refine ⟨ha, ?_⟩
  rintro b ⟨hb, ab⟩
  exact ⟨hb, fun ρ => (ea ρ).trans (ab ρ)⟩

theorem twice_runs (e : Expr) (h : Runtime.spec.pre e) :
    ∃ out, (∃ mid, Runtime.Runs Runtime.simplify e mid ∧ Runtime.Runs Runtime.simplify mid out) ∧
      Runtime.spec.post e out := by
  apply (Runtime.semantics.thenDo Runtime.semantics).implements (c := Runtime.spec) _ e h
  intro x pre
  rw [Semantics.thenDo, wp_bind]
  exact twice_checked x pre

run_meta Alaya.Language.audit [``twice_checked, ``twice_runs]

end Transforms.Resource
