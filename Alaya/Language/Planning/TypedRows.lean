import Alaya.Language.Planning.Calculation

/-! Ordered binary relations with their own type arguments. The fold
retains the entire accumulated operator, even across a change of head. -/
namespace Alaya.Language.Calculation
open Alaya

def row (ts : List RawTy) (r : String) (x y : Raw) : Raw :=
  .app (.app (.const r ts) x) y

namespace Typed

structure Op where
  id : String
  types : List RawTy
  deriving DecidableEq, Repr

abbrev Join := Op → Op → Option Op

def form (op : Op) (x y : Raw) : Raw := row op.types op.id x y

def readRow (x : Raw) : Raw → Option (Op × Raw)
  | .app (.app (.const r us) a) b =>
    if a = x then some (⟨r, us⟩, b) else none
  | _ => none

theorem readRow_iff (x p : Raw) (r : Op) (y : Raw) :
    readRow x p = some (r, y) ↔ p = form r x y := by
  constructor
  · intro h
    unfold readRow at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i ok
    cases ok
    cases h
    rfl
  · rintro rfl
    simp [readRow, form, row]

/-- Given a proof ending at x with relation r, consume precisely ps.
Each head retains all its own type arguments. -/
inductive Continue (join : Join) :
    Op → Raw → List Raw → Op → Raw → Prop where
  | done (r x) : Continue join r x [] r x
  | step {r s t u x y z ps} (rule : join r s = some t)
      (rest : Continue join t y ps u z) :
      Continue join r x (form s x y :: ps) u z

def finish (join : Join) (r : Op) (x : Raw) :
    List Raw → Option (Op × Raw)
  | [] => some (r, x)
  | p :: ps => do
    let (s, y) ← readRow x p
    let t ← join r s
    finish join t y ps

theorem finish_iff (join : Join) (r u : Op) (x z : Raw) (ps : List Raw) :
    finish join r x ps = some (u, z) ↔ Continue join r x ps u z := by
  constructor
  · induction ps generalizing r x with
    | nil =>
      intro h
      simp only [finish, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .done _ _
    | cons p ps ih =>
      intro h
      cases he : readRow x p with
      | none => simp [finish, he] at h
      | some pair =>
        obtain ⟨s, y⟩ := pair
        cases hj : join r s with
        | none => simp [finish, he, hj] at h
        | some t =>
          simp [finish, he, hj] at h
          rw [(readRow_iff ..).mp he]
          exact .step hj (ih _ _ h)
  · intro h
    induction h with
    | done => rfl
    | step rule _ ih => simp [finish, readRow, form, row, rule, ih]

/-- The first row needs no composition theorem. The empty list proves
nothing, even when both endpoints are identical. -/
def checkRows (join : Join) (goal : Raw) (ps : List Raw) : Bool :=
  match goal, ps with
  | .app (.app (.const u ts) x) z, p :: rest =>
    match readRow x p with
    | some (r, y) => decide (finish join r y rest = some (⟨u, ts⟩, z))
    | none => false
  | _, _ => false

theorem checkRows_iff (join : Join) (u : Op) (x z : Raw) (ps : List Raw) :
    checkRows join (form u x z) ps = true ↔
      ∃ r y rest, ps = form r x y :: rest ∧ Continue join r y rest u z := by
  constructor
  · intro h
    cases ps with
    | nil => contradiction
    | cons p rest =>
      cases he : readRow x p with
      | none => simp [checkRows, form, row, he] at h
      | some pair =>
        obtain ⟨r, y⟩ := pair
        simp [checkRows, form, row, he] at h
        exact ⟨r, y, rest, congrArg (· :: rest) ((readRow_iff ..).mp he), (finish_iff ..).mp h⟩
  · rintro ⟨r, y, rest, rfl, h⟩
    simp [checkRows, form, row, readRow, (finish_iff ..).mpr h]

theorem Continue.append {join r t u x y z ps qs}
    (first : Continue join r x ps t y) (last : Continue join t y qs u z) :
    Continue join r x (ps ++ qs) u z := by
  induction first with
  | done => exact last
  | step rule _ ih => exact .step rule (ih last)

/-- Replacement preserves the incoming and outgoing relation as well
as the shared endpoints. No associativity of arbitrary joins is required. -/
theorem Continue.replace {join r s t u w x y z left right before after}
    (a : Continue join r w left s x) (c : Continue join t y right u z)
    (b : Continue join s x before t y) (b' : Continue join s x after t y) :
    Continue join r w (left ++ before ++ right) u z ∧
    Continue join r w (left ++ after ++ right) u z :=
  ⟨(a.append b).append c, (a.append b').append c⟩

/-- Compatibility with the original homogeneous path judgment. Extra
registrations for other result relations are irrelevant. -/
theorem Continue.homogeneous {join r u x z ps}
    (h : Continue join r x ps u z)
    (only : ∀ a b, join a b = some u → a = u ∧ b = u) :
    r = u ∧ Path (.const u.id u.types) x ps z := by
  induction h with
  | done => exact ⟨rfl, .done _⟩
  | step rule _ ih =>
    obtain ⟨rfl, path⟩ := ih only
    obtain ⟨rfl, rfl⟩ := only _ _ rule
    exact ⟨rfl, .step path⟩

theorem homogeneous_iff {join : Join} {r : Op} {x z ps}
    (trans : join r r = some r)
    (only : ∀ a b, join a b = some r → a = r ∧ b = r) :
    checkRows join (form r x z) ps = true ↔ check (form r x z) ps = true := by
  rw [checkRows_iff]
  unfold form row
  rw [check_iff]
  constructor
  · rintro ⟨_, _, _, rfl, h⟩
    obtain ⟨rfl, path⟩ := h.homogeneous only
    exact ⟨by simp, .step path⟩
  · rintro ⟨ne, path⟩
    have lift : ∀ {a qs}, Path (.const r.id r.types) a qs z → Continue join r a qs r z := by
      intro a qs
      induction qs generalizing a with
      | nil => intro h; cases h; exact .done _ _
      | cons p ps ih =>
        intro h
        cases h with
        | step tail => exact .step trans (ih tail)
    cases path with
    | done => contradiction
    | step tail => exact ⟨r, _, _, rfl, lift tail⟩

theorem composeRows {join u x z ps}
    (R : Op → Raw → Raw → Prop)
    (rule : ∀ r s t, join r s = some t → ∀ a b c, R r a b → R s b c → R t a c)
    (checked : checkRows join (form u x z) ps = true)
    (edges : ∀ r a b, form r a b ∈ ps → R r a b) : R u x z := by
  obtain ⟨r, y, rest, rfl, h⟩ := (checkRows_iff ..).mp checked
  have first := edges _ _ _ (.head _)
  have tail : ∀ s a b, form s a b ∈ rest → R s a b :=
    fun _ _ _ m => edges _ _ _ (.tail _ m)
  clear edges checked
  induction h with
  | done => exact first
  | @step r s t _ a b _ _ ok _ ih =>
    exact ih (rule r s t ok x a b first (tail _ _ _ (.head _))) fun _ _ _ m =>
      tail _ _ _ (.tail _ m)

end Typed
run_meta Alaya.Language.audit [``Typed.readRow_iff, ``Typed.finish_iff, ``Typed.checkRows_iff,
  ``Typed.Continue.append, ``Typed.Continue.replace, ``Typed.homogeneous_iff, ``Typed.composeRows]

end Alaya.Language.Calculation
