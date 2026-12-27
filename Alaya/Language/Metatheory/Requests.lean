import Alaya.Language.Metatheory.Review

/-! Relate actual refinement requests to the ordered holes and permission
envelopes of the prepared author expression. -/
namespace Alaya.Language.Refine
open Alaya Alaya.Proof Alaya.Evidence
open Review (bindOk)

variable {job : Obligation} {env : Proof.Environment} {e : Expression} {gaps : List Hole}

def isHole (b : Binding) : Bool := match b.head with | .hole _ => true | _ => false

def Scoped (job : Obligation) (author : Authored) (vs : Views) (gap : Hole) : Prop :=
  gap.job.claim.allowed = author.forHole job.claim.allowed ∧
    gap.job.path = gap.job.claim.name ∧
    ∃ v, find vs gap.binding.within = .ok v ∧ gap.job.facts = v.names ∧
      gap.job.claim.context = v.ctx ∧
      ∃ expected, gap.binding.head = .hole expected ∧
        ∀ p, expected = some p → gap.job.claim.target = p

private abbrev Cursor := List Hole × Std.Legacy.Range

-- A successful iteration emits precisely one request per written hole.
-- Keep a reversed prefix in the invariant to match the production loop.
private theorem ordered {bs : List Binding} {done : List Hole} {i stop : Nat}
    {f : Binding → Cursor → Except String (ForInStep Cursor)} {last : Cursor}
    {P : Hole → Prop}
    (length : i + bs.length = stop)
    (run : forIn bs (done, [i:stop]) f = .ok last)
    (step : ∀ b done i next, i < stop → f b (done, [i:stop]) = .ok next →
      ∃ gap, P gap ∧ gap.binding = b ∧ next = .yield (gap :: done, [i+1:stop])) :
    ∃ gaps, last.1.reverse = done.reverse ++ gaps ∧ gaps.map Hole.binding = bs ∧
      ∀ gap ∈ gaps, P gap := by
  induction bs generalizing done i with
  | nil =>
    rw [List.forIn_nil] at run
    cases run
    exact ⟨[], by simp⟩
  | cons b bs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨next, first, rest⟩ := bindOk run
    rw [List.length_cons] at length
    obtain ⟨gap, good, rfl, rfl⟩ := step b done i next (by omega) first
    obtain ⟨gaps, eq, names, more⟩ := ih (i := i+1) (done := gap :: done) (by omega) rest
    exact ⟨gap :: gaps, by simpa using eq, by simp [names], List.forall_mem_cons.mpr ⟨good, more⟩⟩

theorem planned (ok : work env job = .ok (.refine e gaps)) :
    ∃ author vs, job.authored = some author ∧ prepare job author = .ok (vs,e) ∧
      gaps.map Hole.binding = e.lets.filter isHole ∧ ∀ gap ∈ gaps, Scoped job author vs gap := by
  unfold work at ok
  have made : make env job = .ok (.refine e gaps) := by
    cases h : make env job with
    | error err => rw [h] at ok; contradiction
    | ok v => rw [h] at ok; exact ok
  unfold make at made
  split at made
  · rename_i author found
    split at made
    · obtain ⟨_, _, bad⟩ := bindOk made
      cases bad
    · obtain ⟨⟨vs, input⟩, prepared, rest⟩ := bindOk made
      dsimp only at rest
      split at rest
      · obtain ⟨_, _, bad⟩ := bindOk rest
        cases bad
      · obtain ⟨_, _, rest⟩ := bindOk rest
        split at rest
        · obtain ⟨last, loop, done⟩ := bindOk rest
          cases done
          refine ⟨author, vs, found, prepared, ?_⟩
          have all := ordered (bs := e.lets.filter isHole) (done := []) (i := 0)
            (stop := (e.lets.filter isHole).length) (P := Scoped job author vs)
            (by simp) loop
          suffices ∃ gs, last.1.reverse = ([] : List Hole).reverse ++ gs ∧
              gs.map Hole.binding = e.lets.filter isHole ∧
              ∀ gap ∈ gs, Scoped job author vs gap by
            simpa using this
          apply all
          intro b done i next lt step
          simp only [Std.Stream.next?, lt, ↓reduceIte] at step
          obtain ⟨view, read, step⟩ := bindOk step
          split at step
          · rename_i expected written
            split at step
            · rename_i target known
              obtain ⟨_, _, done⟩ := bindOk step
              cases done
              refine ⟨_, ⟨rfl, rfl, view, read, rfl, rfl, expected, written, ?_⟩, rfl, rfl⟩
              intro p specified
              rw [specified] at known
              cases known
              rfl
            · contradiction
          · contradiction
        · contradiction
  · cases made

theorem envelope (ok : work env job = .ok (.refine e gaps)) {gap : Hole}
    (mem : gap ∈ gaps) : gap.job.claim.allowed ⊆ job.claim.allowed := by
  obtain ⟨author, _, _, _, _, all⟩ := planned ok
  rw [(all gap mem).1]
  exact author.hole_subset job.claim.allowed

run_meta Alaya.Language.audit [``planned, ``envelope]
#print axioms planned
end Alaya.Language.Refine
