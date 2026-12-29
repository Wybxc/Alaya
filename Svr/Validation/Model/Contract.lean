import Svr.Validation.Model.Selection
import Svr.Validation.Borrow.Selector

/-! The caller uses the trait's clause at the selected dictionary. Each
borrow provider proves that clause against its own execution semantics. -/
namespace Svr.Model.Selection
open Svr.Borrow

def contract (accepts : Accepts) : Svr.Spec.Contract Pair View where
  pre := valid
  post p r := accepts p.1 p.2 r.entry ∧ ∃ i, Field p i r

structure Implements (s : Service) (d : Dictionary) (run : Provider) : Prop where
  field : d.footprint = .fieldOf
  provided : ∃ accepts, meaning s d = some accepts ∧ Provides run (contract accepts)

/-- A generic caller only needs the selected member and the common contract. -/
theorem Implements.call {s : Service} {d : Dictionary} {run : Provider} {a : Accepts}
    (verified : Implements s d run) (selected : meaning s d = some a) :
    Provides run (contract a) := by
  obtain ⟨b, chosen, result⟩ := verified.provided
  obtain rfl := Option.some.inj (chosen.symm.trans selected)
  exact result

theorem first_verified : Implements .first instances.first (Selector.run Selector.firstCode) := by
  refine ⟨rfl, _, first_meaning, ?_⟩
  intro l k p hp
  apply (Selector.first_correct l k p hp).mono
  rintro _ ⟨i, rfl, field⟩
  exact ⟨i, rfl, field.1, .left, field⟩

/-- Each implementation proves the two inequalities for the actual field it
returns. Equality of the inputs leaves its choice of field unconstrained. -/
theorem check_larger (code : Selector.Program)
    (checked : ∀ p, valid p → p.1 ≤ get p (Selector.select p code) ∧
      p.2 ≤ get p (Selector.select p code)) :
    Implements .larger instances.larger (Selector.run code) := by
  refine ⟨rfl, _, larger_meaning, (Selector.provides_iff _ _).mpr ?_⟩
  intro k p hp
  exact ⟨checked p hp, _, field_verified hp⟩

/-- Derive the existing client abstraction from the mathematical bound
and the field guarantee. The bound alone would allow an arbitrary upper bound. -/
theorem as_larger {run : Provider} (h : Implements .larger instances.larger run) :
    Provides run larger := by
  intro l k p hp
  apply (h.call larger_meaning l k p hp).mono
  rintro _ ⟨i, rfl, bounds, field⟩
  refine ⟨i, rfl, ?_, field⟩
  change p.1 ≤ get p i ∧ p.2 ≤ get p i at bounds
  change get p i = maximum p
  unfold maximum
  cases i <;> simp only [Svr.Borrow.get] at bounds ⊢ <;> omega

theorem wrong_instance :
    ¬ Implements .larger instances.larger (Selector.run Selector.firstCode) := by
  intro h
  have bad := (Selector.provides_larger _).mp (as_larger h) (1, 2) (by simp [valid, word])
  exact (by decide : (1 : Int) ≠ 2) bad

end Svr.Model.Selection
