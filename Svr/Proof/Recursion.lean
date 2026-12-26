import Svr.Proof.Program

namespace Svr.Script
open Alaya.Examples

variable {A B D : Type} (c : Contract A B) (lt : D → D → Prop) (key : A → D)

/-- A recursive reference has an extra precondition. All components
other than the measure are free to change. -/
def below (limit : D) : Contract A B :=
  ⟨fun x => lt (key x) limit ∧ c.pre x, c.post⟩

theorem wp_rec (limit : D) (ih : (below c lt key limit).Valid) (x : A)
    {V : Type} (rest : B → Program V) (K : V → Prop) :
    wp (invoke (below c lt key limit) ih x rest) K ↔
      (lt (key x) limit ∧ c.pre x) ∧ ∀ b, c.post x b → wp (rest b) K :=
  wp_call _ ih x rest

/-- No circular contract assumption. The body is checked with access
only to calls at strictly smaller keys. -/
theorem recursive (wf : WellFounded lt)
    (body : ∀ x : A, (below c lt key (key x)).Valid → Program B)
    (check : ∀ x, c.pre x → ∀ ih, wp (body x ih) (c.post x)) : c.Valid := by
  let motive := fun d => ∀ x, key x = d → c.pre x → ∃ b, c.post x b
  have allKeys : ∀ d, motive d := by
    intro d
    refine wf.induction d ?_
    intro curr ih x equal pre
    have prev : (below c lt key (key x)).Valid := by
      intro y hy
      exact ih (key y) (equal ▸ hy.1) y rfl hy.2
    exact Block.returns _ (check x pre prev)
  exact fun x => allKeys _ x rfl

/-- The non-recursive use of a registered elimination principle needs a
rebuild proof. Branch scopes, including any IHs, live inside each task. -/
def refinePlan {Task : Type} {valid : Task → Prop} {target : Task}
    (branches : D → Task) (recover : (∀ i, valid (branches i)) → valid target)
    (sub : ∀ i, Plan valid (branches i)) : Plan valid target :=
  .refine branches recover sub

theorem self_call_rejected (wf : WellFounded lt) (x : A) :
    ¬ (below c lt key (key x)).pre x :=
  fun h => wf.induction (C := fun d => ¬ lt d d) (key x)
    (fun d ih bad => ih d bad bad) h.1

run_meta Svr.audit [``recursive, ``wp_rec, ``self_call_rejected]

end Svr.Script
