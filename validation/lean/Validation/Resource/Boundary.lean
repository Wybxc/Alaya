import Svr.Logic.Semantics
import Validation.Runtime.Correct

/-! Project runtime theorems into proof programs. Runtime state and
observations enter the pure world only through a proved interface. -/
namespace Validation.Resource
open Svr
open Svr.Logic Svr.Spec
open Validation.Math.Expressions

def twice (e : Expr) : Block Expr :=
  invoke Owned.spec Owned.callable e fun a =>
  invoke Owned.spec Owned.callable a ret

theorem twice_checked : Checks Owned.spec twice := by
  intro e he
  unfold twice
  apply (wp_call _ _ _ _).mpr
  refine ⟨he, ?_⟩
  rintro a ⟨ha, ea⟩
  apply (wp_call _ _ _ _).mpr
  refine ⟨ha, ?_⟩
  rintro b ⟨hb, ab⟩
  exact ⟨hb, fun ρ => (ea ρ).trans (ab ρ)⟩

theorem twice_runs (e : Expr) (h : Owned.spec.pre e) :
    ∃ out, (∃ mid, Owned.Runs Owned.simplify e mid ∧ Owned.Runs Owned.simplify mid out) ∧
      Owned.spec.post e out := by
  apply (Owned.semantics.thenDo Owned.semantics).implements (c := Owned.spec) _ e h
  intro x pre
  rw [Semantics.thenDo, wp_bind]
  exact twice_checked x pre

run_meta Alaya.Language.audit [``twice_checked, ``twice_runs]

end Validation.Resource
