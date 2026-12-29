import Svr.Spec.Contract
import Transforms.Runtime.Correct

/-! Compose the public relation, then discharge both calls against the
simplifier's own execution relation. -/
namespace Transforms.Resource
open Svr.Spec
open Laws.Math.Expressions

def twice : Contract Expr Expr := Runtime.spec.andThen Runtime.spec

theorem twice_checked (e : Expr) (he : Runtime.spec.pre e) :
    twice.call e (Runtime.spec.post e) := by
  apply (Contract.call_andThen ..).mpr
  refine ⟨he, ?_⟩
  rintro a ⟨ha, ea⟩
  refine ⟨ha, ?_⟩
  rintro b ⟨hb, ab⟩
  exact ⟨hb, fun ρ => (ea ρ).trans (ab ρ)⟩

theorem twice_runs (e : Expr) (h : Runtime.spec.pre e) :
    ∃ out, (∃ mid, Runtime.Runs Runtime.simplify e mid ∧ Runtime.Runs Runtime.simplify mid out) ∧
      Runtime.spec.post e out := by
  have first := (Contract.call_andThen ..).mp (twice_checked e h)
  obtain ⟨mid, ran, next⟩ := Runtime.spec.call_run Runtime.correct.2 (fun x _ => Runtime.total x) first
  obtain ⟨out, done, post⟩ := Runtime.spec.call_run Runtime.correct.2 (fun x _ => Runtime.total x) next
  exact ⟨out, ⟨mid, ran, done⟩, post⟩

run_meta Alaya.Language.audit [``twice_checked, ``twice_runs]

end Transforms.Resource
