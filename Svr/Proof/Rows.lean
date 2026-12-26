import Svr.Proof.Calculation

/-! A row can change the relation while preserving the shared endpoint.
The checker uses a left fold. It never chooses a different bracketing,
inserts an edge or uses the goal to disambiguate a composition rule. -/
namespace Svr.Proofs.Calculation
open Alaya

abbrev Join := String → String → Option String

def authorized (table : List CompositionRule) (permit : String → Bool) : Join :=
  fun a b => do
    let j ← CompositionRule.select table a b
    if permit j.rule then some j.result else none

theorem authorized_iff (table : List CompositionRule) (permit : String → Bool)
    (a b c : String) :
    authorized table permit a b = some c ↔
    ∃ j, table.filter (fun k => k.left == a && k.right == b) = [j] ∧
      permit j.rule = true ∧ j.result = c := by
  simp only [← CompositionRule.select_iff]
  unfold authorized
  cases CompositionRule.select table a b with
  | none => simp
  | some j => cases h : permit j.rule <;> simp [h]

def row (ts : List RawTy) (r : String) (x y : Raw) : Raw :=
  .app (.app (.const r ts) x) y

def readRow (ts : List RawTy) (x : Raw) : Raw → Option (String × Raw)
  | .app (.app (.const r us) a) b =>
    if us = ts ∧ a = x then some (r, b) else none
  | _ => none

theorem readRow_iff (ts : List RawTy) (x p : Raw) (r : String) (y : Raw) :
    readRow ts x p = some (r, y) ↔ p = row ts r x y := by
  constructor
  · intro h
    unfold readRow at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i ok
    obtain ⟨rfl, rfl⟩ := ok
    cases h
    rfl
  · rintro rfl
    simp [readRow, row]

/-- Given a proof ending at x with relation r, consume precisely ps.
Use the same type arguments for all heads and joins. -/
inductive Continue (join : Join) (ts : List RawTy) :
    String → Raw → List Raw → String → Raw → Prop where
  | done (r x) : Continue join ts r x [] r x
  | step {r s t u x y z ps} (rule : join r s = some t)
      (rest : Continue join ts t y ps u z) :
      Continue join ts r x (row ts s x y :: ps) u z

def finish (join : Join) (ts : List RawTy) (r : String) (x : Raw) :
    List Raw → Option (String × Raw)
  | [] => some (r, x)
  | p :: ps => do
    let (s, y) ← readRow ts x p
    let t ← join r s
    finish join ts t y ps

theorem finish_iff (join : Join) (ts : List RawTy) (r u : String) (x z : Raw) (ps : List Raw) :
    finish join ts r x ps = some (u, z) ↔ Continue join ts r x ps u z := by
  constructor
  · induction ps generalizing r x with
    | nil =>
      intro h
      simp only [finish, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .done _ _
    | cons p ps ih =>
      intro h
      cases he : readRow ts x p with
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
    | step rule _ ih => simp [finish, readRow, row, rule, ih]

/-- The first row needs no composition theorem. The empty list proves
nothing, even when both endpoints are identical. -/
def checkRows (join : Join) (goal : Raw) (ps : List Raw) : Bool :=
  match goal, ps with
  | .app (.app (.const u ts) x) z, p :: rest =>
    match readRow ts x p with
    | some (r, y) => decide (finish join ts r y rest = some (u, z))
    | none => false
  | _, _ => false

theorem checkRows_iff (join : Join) (ts : List RawTy) (u : String) (x z : Raw) (ps : List Raw) :
    checkRows join (row ts u x z) ps = true ↔
      ∃ r y rest, ps = row ts r x y :: rest ∧ Continue join ts r y rest u z := by
  constructor
  · intro h
    cases ps with
    | nil => contradiction
    | cons p rest =>
      cases he : readRow ts x p with
      | none => simp [checkRows, row, he] at h
      | some pair =>
        obtain ⟨r, y⟩ := pair
        simp [checkRows, row, he] at h
        exact ⟨r, y, rest, congrArg (· :: rest) ((readRow_iff ..).mp he), (finish_iff ..).mp h⟩
  · rintro ⟨r, y, rest, rfl, h⟩
    simp [checkRows, row, readRow, (finish_iff ..).mpr h]

theorem Continue.append {join ts r t u x y z ps qs}
    (first : Continue join ts r x ps t y) (last : Continue join ts t y qs u z) :
    Continue join ts r x (ps ++ qs) u z := by
  induction first with
  | done => exact last
  | step rule _ ih => exact .step rule (ih last)

/-- Replacement preserves the incoming and outgoing relation as well
as the shared endpoints. No associativity of arbitrary joins is required. -/
theorem Continue.replace {join ts r s t u w x y z left right before after}
    (a : Continue join ts r w left s x) (c : Continue join ts t y right u z)
    (b : Continue join ts s x before t y) (b' : Continue join ts s x after t y) :
    Continue join ts r w (left ++ before ++ right) u z ∧
    Continue join ts r w (left ++ after ++ right) u z :=
  ⟨(a.append b).append c, (a.append b').append c⟩

/-- Compatibility with the original homogeneous path judgment. Extra
registrations for other result relations are irrelevant. -/
theorem Continue.homogeneous {join ts r u x z ps}
    (h : Continue join ts r x ps u z)
    (only : ∀ a b, join a b = some u → a = u ∧ b = u) :
    r = u ∧ Path (.const u ts) x ps z := by
  induction h with
  | done => exact ⟨rfl, .done _⟩
  | step rule _ ih =>
    obtain ⟨rfl, path⟩ := ih only
    obtain ⟨rfl, rfl⟩ := only _ _ rule
    exact ⟨rfl, .step path⟩

theorem homogeneous_iff {join : Join} {ts : List RawTy} {r : String} {x z ps}
    (trans : join r r = some r)
    (only : ∀ a b, join a b = some r → a = r ∧ b = r) :
    checkRows join (row ts r x z) ps = true ↔ check (row ts r x z) ps = true := by
  rw [checkRows_iff]
  unfold row
  rw [check_iff]
  constructor
  · rintro ⟨_, _, _, rfl, h⟩
    obtain ⟨rfl, path⟩ := h.homogeneous only
    exact ⟨by simp, .step path⟩
  · rintro ⟨ne, path⟩
    have lift : ∀ {a qs}, Path (.const r ts) a qs z → Continue join ts r a qs r z := by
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

theorem composeRows {join ts u x z ps}
    (R : String → Raw → Raw → Prop)
    (rule : ∀ r s t, join r s = some t → ∀ a b c, R r a b → R s b c → R t a c)
    (checked : checkRows join (row ts u x z) ps = true)
    (edges : ∀ r a b, row ts r a b ∈ ps → R r a b) : R u x z := by
  obtain ⟨r, y, rest, rfl, h⟩ := (checkRows_iff ..).mp checked
  have first := edges _ _ _ (.head _)
  have tail : ∀ s a b, row ts s a b ∈ rest → R s a b :=
    fun _ _ _ m => edges _ _ _ (.tail _ m)
  clear edges checked
  induction h with
  | done => exact first
  | @step r s t _ a b _ _ ok _ ih =>
    exact ih (rule r s t ok x a b first (tail _ _ _ (.head _))) fun _ _ _ m =>
      tail _ _ _ (.tail _ m)

run_meta Svr.audit [``authorized_iff, ``readRow_iff, ``finish_iff, ``checkRows_iff,
  ``Continue.append, ``Continue.replace, ``homogeneous_iff, ``composeRows]
#print axioms checkRows_iff
#print axioms composeRows

end Svr.Proofs.Calculation
