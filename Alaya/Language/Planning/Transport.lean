import Alaya.Language.Planning.Rows

/-! Transport across either endpoint of a binary relation. The
orientation of the equality is fixed by the two adjacent rows.
Equality followed by equality still uses the registered theorem. -/
namespace Alaya.Language.Calculation.Typed
open Alaya

inductive Method where
  | left
  | right
  | registered (join : CompositionRule)
  deriving Repr

def Method.result (a b : Op) : Method → Op
  | .left => b
  | .right => a
  | .registered j => ⟨j.result, a.types⟩

def Method.available (permit : String → Bool) : Method → Bool
  | .left | .right => true
  | .registered j => permit j.rule

def leftEq (a b : Op) : Prop := a.id = "Eq" ∧ b.id ≠ "Eq"
def rightEq (a b : Op) : Prop := a.id ≠ "Eq" ∧ b.id = "Eq"

instance (a b : Op) : Decidable (leftEq a b) := by unfold leftEq; infer_instance
instance (a b : Op) : Decidable (rightEq a b) := by unfold rightEq; infer_instance

def matching (rules : List CompositionRule) (a b : Op) :=
  rules.filter fun j => j.left == a.id && j.right == b.id

/-- An additional registration for the same pair would make the
direction ambiguous. Reject it before checking any permissions. -/
def choose (rules : List CompositionRule) (a b : Op) : Option Method :=
  if leftEq a b then
    if a.types.length = 1 ∧ matching rules a b = [] then some .left else none
  else if rightEq a b then
    if b.types.length = 1 ∧ matching rules a b = [] then some .right else none
  else if a.types = b.types then
    (CompositionRule.select rules a.id b.id).map Method.registered
  else none

def permitted (rules : List CompositionRule) (permit : String → Bool) : Join :=
  fun a b => do
    let m ← choose rules a b
    if m.available permit then some (m.result a b) else none

variable {rules : List CompositionRule} {permit : String → Bool} {a b c : Op}

theorem registered (left : ¬ leftEq a b) (right : ¬ rightEq a b) :
    permitted rules permit a b = uniform (authorized rules permit) a b := by
  by_cases types : a.types = b.types
  · cases h : CompositionRule.select rules a.id b.id with
    | none => simp [permitted, choose, uniform, authorized, left, right, h, types]
    | some j =>
      cases hp : permit j.rule <;>
        simp [permitted, choose, uniform, authorized, left, right, h, types, Method.available,
          Method.result, hp]
  · simp [permitted, choose, uniform, left, right, types]

theorem permitted_iff :
    permitted rules permit a b = some c ↔
    (leftEq a b ∧ a.types.length = 1 ∧ matching rules a b = [] ∧ b = c) ∨
    (rightEq a b ∧ b.types.length = 1 ∧ matching rules a b = [] ∧ a = c) ∨
    (¬ leftEq a b ∧ ¬ rightEq a b ∧ a.types = c.types ∧ b.types = c.types ∧
      ∃ j, matching rules a b = [j] ∧ permit j.rule = true ∧ j.result = c.id) := by
  by_cases l : leftEq a b
  · have r : ¬ rightEq a b := fun h => h.1 l.1
    by_cases ok : a.types.length = 1 ∧ matching rules a b = [] <;>
      simp [permitted, choose, l, r, ok, Method.available, Method.result] <;> grind
  by_cases r : rightEq a b
  · by_cases ok : b.types.length = 1 ∧ matching rules a b = [] <;>
      simp [permitted, choose, l, r, ok, Method.available, Method.result] <;> grind
  simp only [registered l r, uniform_iff, authorized_iff]
  simp [matching, l, r]

/-- A semantic instance can supply the meaning of endpoints and of
each relation. Only the registered joins require composition laws.
An equality is used once in its stated orientation. -/
theorem compose {α : Type} (value : Raw → α) (R : Op → α → α → Prop)
    (equality : ∀ op, op.id = "Eq" → op.types.length = 1 →
      ∀ a b, R op a b → a = b)
    (law : ∀ a b c, uniform (authorized rules permit) a b = some c →
      ∀ x y z, R a x y → R b y z → R c x z)
    {op : Op} {x z : Raw} {ps : List Raw}
    (checked : checkRows (permitted rules permit) (form op x z) ps = true)
    (edges : ∀ r a b, form r a b ∈ ps → R r (value a) (value b)) :
    R op (value x) (value z) := by
  apply composeRows (fun r a b => R r (value a) (value b)) _ checked edges
  intro a b c joined l m n p q
  rcases permitted_iff.mp joined with
    ⟨head, types, _, rfl⟩ | ⟨head, types, _, rfl⟩ | ⟨h, k, _⟩
  · rw [equality _ head.1 types _ _ p]
    exact q
  · rw [← equality _ head.2 types _ _ q]
    exact p
  · rw [registered h k] at joined
    exact law _ _ _ joined _ _ _ p q

theorem eq_trans_only {ts us : List RawTy} :
    permitted rules permit ⟨"Eq",ts⟩ ⟨"Eq",us⟩ = some c ↔
    ts = c.types ∧ us = c.types ∧
      ∃ j, matching rules ⟨"Eq",ts⟩ ⟨"Eq",us⟩ = [j] ∧
        permit j.rule = true ∧ j.result = c.id := by
  simp [permitted_iff, leftEq, rightEq]

run_meta Alaya.Language.audit [``permitted_iff, ``compose, ``registered, ``eq_trans_only]
#print axioms compose

end Alaya.Language.Calculation.Typed
