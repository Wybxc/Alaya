import Alaya.Language.Linking.Interface

/-! The public interface fixes which calls must be named by a site
restriction. These requirements apply before checking an answer, even
if the call has no premises and therefore no solver jobs. -/
namespace Alaya.Language.Permissions
open Alaya.Language Alaya Alaya.Proof

theorem planner {f : Focus} {inv : Invocation} {hint : Hint}
    {site : Site} {name : String} {k : Focus → Build StepId}
    {draft final : Draft} {proof : StepId} {ids : List String}
    (external : inv.id ∈ f.input.external) (only : hint.usingOnly = some ids)
    (ok : (f.call site name inv hint k).run draft = .ok (proof, final)) :
    inv.id ∈ ids := by
  by_cases present : inv.id ∈ ids
  · exact present
  have denied : (f.checkImport inv hint).run draft =
      .error s!"permission: public call {inv.id} is not allowed" := by
    unfold Focus.checkImport
    simp only [List.contains_iff_mem, external, only, present, ↓reduceIte]
    rfl
  unfold Focus.call at ok
  rw [StateT.run_bind, denied] at ok
  contradiction

theorem source {r : Intent.Registry} {g : Intent.Context} {inv : Invocation} {hint : Hint}
    {site : Site} {name : String} {out : Intent.CallScope} {ids : List String}
    (external : inv.id ∈ r.external) (only : hint.usingOnly = some ids)
    (ok : Intent.callScope r g site name inv hint = .ok out) :
    inv.id ∈ ids := by
  by_cases present : inv.id ∈ ids
  · exact present
  unfold Intent.callScope at ok
  simp only [List.contains_iff_mem, external, only, present, ↓reduceIte] at ok
  simp only [Bind.bind, Except.bind] at ok
  split at ok <;> contradiction

private theorem extend (step : Input → Law → Input)
    (fixed : ∀ i d, (step i d).external = i.external)
    (laws : List Law) (i : Input) : (laws.foldl step i).external = i.external := by
  induction laws generalizing i with
  | nil => rfl
  | cons d ds ih => exact (ih (step i d)).trans (fixed i d)

theorem public_names (h : Interface) (basis : Basis) (out : Lean.Name) :
    (h.client basis out).external = h.laws.map Law.id := by
  simp only [Interface.client]
  rw [extend]
  exact fun _ _ => rfl

theorem registry (i : Input) (p : Program) :
    (Intent.registry i p).external = i.external := rfl

theorem unchanged (i : Input) (d : Law) (rule : Rule) :
    (i.extend d rule).external = i.external := rfl

run_meta Alaya.Language.audit [``planner, ``source, ``unchanged, ``registry, ``public_names]
#print axioms planner
#print axioms source
end Alaya.Language.Permissions
