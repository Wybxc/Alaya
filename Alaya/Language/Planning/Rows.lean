import Alaya.Language.Planning.TypedRows

/-! A row can change the relation while preserving the shared endpoint.
The checker uses a left fold. It never chooses a different bracketing,
inserts an edge or uses the goal to disambiguate a composition rule. -/
namespace Alaya.Language.Calculation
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

/-- Existing relation tables are the fragment where the arguments
on the two inputs and the result are identical. -/
def uniform (join : Join) : Typed.Join := fun a b =>
  if a.types = b.types then (join a.id b.id).map (⟨·, a.types⟩) else none

theorem uniform_iff {join : Join} {a b c : Typed.Op} :
    uniform join a b = some c ↔
      a.types = c.types ∧ b.types = c.types ∧ join a.id b.id = some c.id := by
  obtain ⟨a,x⟩ := a
  obtain ⟨b,y⟩ := b
  obtain ⟨c,z⟩ := c
  simp only [uniform]
  split
  · subst y
    cases h : join a b with
    | none => simp
    | some k => by_cases e : k = c <;> simp [e, and_comm]
  · rename_i different
    simp only [reduceCtorEq, false_iff]
    rintro ⟨l,r,_⟩
    exact different (l.trans r.symm)

theorem Continue.typed {join ts a b x y ps} (h : Continue join ts a x ps b y) :
    Typed.Continue (uniform join) ⟨a,ts⟩ x ps ⟨b,ts⟩ y := by
  induction h with
  | done => exact .done _ _
  | @step r s t u l m z rest link _ ih =>
    exact .step (s := ⟨s,ts⟩) (t := ⟨t,ts⟩) (uniform_iff.mpr ⟨rfl,rfl,link⟩) ih

theorem Typed.Continue.common {join a b x y ps}
    (h : Typed.Continue (uniform join) a x ps b y) :
    a.types = b.types ∧ Calculation.Continue join b.types a.id x ps b.id y := by
  induction h with
  | done => exact ⟨rfl, .done _ _⟩
  | @step r s t u l m z rest link _ ih =>
    obtain ⟨left,right,rule⟩ := uniform_iff.mp link
    have same := right.trans ih.1
    refine ⟨left.trans ih.1, ?_⟩
    unfold Typed.form
    rw [same]
    exact .step rule ih.2

def finish (join : Join) (ts : List RawTy) (r : String) (x : Raw) (ps : List Raw) :
    Option (String × Raw) :=
  (Typed.finish (uniform join) ⟨r,ts⟩ x ps).map fun (op,y) => (op.id,y)

theorem finish_iff (join : Join) (ts : List RawTy) (r u : String) (x z : Raw) (ps : List Raw) :
    finish join ts r x ps = some (u, z) ↔ Continue join ts r x ps u z := by
  unfold finish
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨k,last⟩, done, eq⟩
    obtain ⟨types, path⟩ := ((Typed.finish_iff ..).mp done).common
    cases eq
    change ts = k.types at types
    subst ts
    exact path
  · intro h
    exact ⟨(⟨u,ts⟩,z), (Typed.finish_iff ..).mpr h.typed, rfl⟩

def checkRows (join : Join) := Typed.checkRows (uniform join)

theorem checkRows_iff (join : Join) (ts : List RawTy) (u : String) (x z : Raw) (ps : List Raw) :
    checkRows join (row ts u x z) ps = true ↔
      ∃ r y rest, ps = row ts r x y :: rest ∧ Continue join ts r y rest u z := by
  change Typed.checkRows (uniform join) (Typed.form ⟨u,ts⟩ x z) ps = true ↔ _
  rw [Typed.checkRows_iff]
  constructor
  · rintro ⟨⟨r,us⟩,y,rest,rfl,h⟩
    obtain ⟨eq, path⟩ := h.common
    change us = ts at eq
    subst us
    exact ⟨r,y,rest,rfl,path⟩
  · rintro ⟨r,y,rest,rfl,h⟩
    exact ⟨⟨r,ts⟩,y,rest,rfl,h.typed⟩

theorem Continue.append {join ts r t u x y z ps qs}
    (first : Continue join ts r x ps t y) (last : Continue join ts t y qs u z) :
    Continue join ts r x (ps ++ qs) u z :=
  (first.typed.append last.typed).common.2

/-- Replacement preserves the incoming and outgoing relation as well
as the shared endpoints. No associativity of arbitrary joins is required. -/
theorem Continue.replace {join ts r s t u w x y z left right before after}
    (a : Continue join ts r w left s x) (c : Continue join ts t y right u z)
    (b : Continue join ts s x before t y) (b' : Continue join ts s x after t y) :
    Continue join ts r w (left ++ before ++ right) u z ∧
    Continue join ts r w (left ++ after ++ right) u z :=
  ⟨(a.append b).append c, (a.append b').append c⟩

private theorem unique_uniform {join : Join} {ts : List RawTy} {u : String}
    (only : ∀ a b, join a b = some u → a = u ∧ b = u)
    (a b : Typed.Op) (link : uniform join a b = some ⟨u,ts⟩) :
    a = ⟨u,ts⟩ ∧ b = ⟨u,ts⟩ := by
  obtain ⟨l,r,h⟩ := uniform_iff.mp link
  obtain ⟨left,right⟩ := only _ _ h
  exact ⟨congr (congrArg Typed.Op.mk left) l, congr (congrArg Typed.Op.mk right) r⟩

theorem Continue.homogeneous {join ts r u x z ps}
    (h : Continue join ts r x ps u z)
    (only : ∀ a b, join a b = some u → a = u ∧ b = u) :
    r = u ∧ Path (.const u ts) x ps z := by
  obtain ⟨eq,path⟩ := h.typed.homogeneous (unique_uniform only)
  exact ⟨congrArg Typed.Op.id eq, path⟩

theorem homogeneous_iff {join : Join} {ts : List RawTy} {r : String} {x z ps}
    (trans : join r r = some r)
    (only : ∀ a b, join a b = some r → a = r ∧ b = r) :
    checkRows join (row ts r x z) ps = true ↔ check (row ts r x z) ps = true :=
  Typed.homogeneous_iff (r := ⟨r,ts⟩) (uniform_iff.mpr ⟨rfl,rfl,trans⟩) (unique_uniform only)

theorem composeRows {join ts u x z ps}
    (R : String → Raw → Raw → Prop)
    (rule : ∀ r s t, join r s = some t → ∀ a b c, R r a b → R s b c → R t a c)
    (checked : checkRows join (row ts u x z) ps = true)
    (edges : ∀ r a b, row ts r a b ∈ ps → R r a b) : R u x z := by
  have result := Typed.composeRows (join := uniform join) (u := ⟨u,ts⟩)
    (x := x) (z := z) (ps := ps) (fun a x y => a.types = ts → R a.id x y)
  apply result _ checked _ rfl
  · intro a b c h x y z p q types
    obtain ⟨l,r,link⟩ := uniform_iff.mp h
    exact rule _ _ _ link x y z (p (l.trans types)) (q (r.trans types))
  · intro a x y present same
    unfold Typed.form at present
    rw [same] at present
    exact edges _ _ _ present

run_meta Alaya.Language.audit [``authorized_iff, ``uniform_iff, ``Continue.typed, ``Typed.Continue.common,
  ``readRow_iff, ``finish_iff, ``checkRows_iff, ``Continue.append,
  ``Continue.replace, ``homogeneous_iff, ``composeRows]
#print axioms checkRows_iff
#print axioms composeRows

end Alaya.Language.Calculation
