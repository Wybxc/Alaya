import Alaya.Language.Checking.Intent
import Alaya.Syntax.Comparison

/-! The structural induction hypothesis is part of the lexical context,
not a registered theorem about the function currently being proved. -/
namespace Alaya.Language.Capture
open Alaya Alaya.Proof

variable {f : Focus} {c : Invocation} {d : Law} {draft final : Draft}
    {out : Called} {p : Raw}

theorem inherited (ordinary : d.decreases = none) :
    (f.openLaw d p).inductionId = f.inductionId ∧
    (f.openLaw d p).smaller = f.smaller := by
  simp [Focus.openLaw, ordinary]

theorem new_induction {i : Nat} (structural : d.decreases = some i) :
    (f.openLaw d p).inductionId = some d.id ∧ (f.openLaw d p).smaller = [] := by
  simp [Focus.openLaw, structural]

theorem selects_iff {ref : RecRef} :
    Focus.selects c ref = true ↔
      ref.law.id = c.id ∧
        ∃ key, ref.law.decreases = some key ∧ c.arguments[key]? = some ref.subject := by
  cases key : ref.law.decreases <;> simp [Focus.selects, key]

private theorem bindOk {α β : Type} {x : Build α} {k : α → Build β} {y : β}
    (run : (x >>= k).run draft = .ok (y, final)) :
    ∃ a state, x.run draft = .ok (a, state) ∧ (k a).run state = .ok (y, final) := by
  change (x.run draft >>= fun (a, s) => (k a).run s) = .ok (y, final) at run
  cases h : x.run draft with
  | error => rw [h] at run; contradiction
  | ok result =>
    obtain ⟨a,state⟩ := result
    rw [h] at run
    exact ⟨_, _, rfl, run⟩

theorem selected (active : f.structural c.id = true)
    (ok : (f.resolve c).run draft = .ok (out, final)) :
    ∃ args state, (c.arguments.mapM f.read).run draft = .ok (args, state) ∧
      ∃ ref ∈ f.smaller, ref.law.id = c.id ∧
        ∃ key, ref.law.decreases = some key ∧ args[key]? = some ref.subject := by
  unfold Focus.resolve at ok
  obtain ⟨args, state, read, step⟩ := bindOk ok
  refine ⟨args, state, read, ?_⟩
  simp only [active, ↓reduceIte] at step
  split at step
  · rename_i ref found
    exact ⟨ref, List.mem_of_find?_eq_some found, selects_iff.mp (List.find?_some found)⟩
  · contradiction

private theorem reads {xs args : List Raw}
    (ok : (xs.mapM f.read).run draft = .ok (args, final)) :
    final = draft ∧ xs.mapM (fill f.slots 0) = .ok args := by
  induction xs generalizing draft final args with
  | nil => cases ok; exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨a, u, hx, tail⟩ := bindOk ok
    obtain ⟨as, v, hi, done⟩ := bindOk tail
    cases done
    obtain ⟨rfl, more⟩ := ih hi
    unfold Focus.read liftResult at hx
    split at hx
    · rename_i value read
      cases hx
      rw [List.mapM_cons, read, more]
      exact ⟨rfl, rfl⟩
    · contradiction

/-- The chosen smaller subject must equal the source argument with
lexical slots filled. There is no alternative global-rule path. -/
theorem checked (active : f.inductionId = some c.id)
    (ok : (f.resolve c).run draft = .ok (out, final)) :
    ∃ args, c.arguments.mapM (fill f.slots 0) = .ok args ∧
      ∃ ref ∈ f.smaller, ref.law.id = c.id ∧
        ∃ key, ref.law.decreases = some key ∧ args[key]? = some ref.subject := by
  have h : f.structural c.id = true := by simp [Focus.structural, active]
  obtain ⟨args, _, read, rest⟩ := selected h ok
  exact ⟨args, (reads read).2, rest⟩

/-- An empty branch cannot use the recursive name as a fallback.
The same holds after entering any ordinary embedded proof. -/
theorem no_field (active : f.inductionId = some c.id) (empty : f.smaller = []) :
    (f.resolve c).run draft ≠ .ok (out, final) := by
  intro ok
  obtain ⟨_, _, ref, mem, _⟩ := checked active ok
  rw [empty] at mem
  contradiction

/-- Both passes must justify the very same argument whenever the
lexical slots and the declared decreasing parameter agree. They need
not have constructed their lists of accessible fields the same way. -/
theorem common_field {g : Intent.Context} {header : Intent.Header} {key : Nat}
    {fields : List Raw} {profile : Intent.Registry} {site : Site} {name : String}
    {hint : Hint} {scope : Intent.CallScope}
    (slots : f.slots = g.terms)
    (index : ∀ r ∈ f.smaller, r.law.id = c.id → r.law.decreases = some key)
    (active : f.inductionId = some c.id)
    (reading : g.recursive = some (header, key, fields)) (named : header.name = c.id)
    (plan : (f.resolve c).run draft = .ok (out, final))
    (source : Intent.callScope profile g site name c hint = .ok scope) :
    ∃ args, c.arguments.mapM (fill f.slots 0) = .ok args ∧
      ∃ ref ∈ f.smaller, ref.law.id = c.id ∧ ref.subject ∈ fields ∧
        args[key]? = some ref.subject := by
  obtain ⟨args, read, ref, mem, same, k, atKey, actual⟩ := checked active plan
  obtain ⟨args', read', term, allowed, expected⟩ := Intent.required_field reading named source
  rw [index ref mem same] at atKey
  cases atKey
  rw [← slots, read] at read'
  cases read'
  rw [actual] at expected
  cases expected
  exact ⟨args, read, ref, mem, same, allowed, actual⟩

run_meta Alaya.Language.audit [``inherited, ``new_induction, ``selects_iff, ``selected,
  ``checked, ``no_field, ``Intent.required_field, ``common_field]
#print axioms checked
#print axioms common_field

end Alaya.Language.Capture
