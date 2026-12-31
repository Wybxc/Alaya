import Svr.Spec.Assertion
import Svr.Logic.Program.Frame
import Svr.Logic.Places.Ownership

/-! A view gives a formula its BI meaning, with one assertion per
occurrence. Resolution of a place and access to the actual heap are
separate obligations. The equations below preserve the unused frame. -/
namespace Svr.Logic.Spatial.View
open Svr.Semantics Svr.Spec Noel Jingle.Std
open scoped Noel.Logic

section
variable {A : Type} [BI A] (cell : Nat → Int → A) (s : Values)

private def bindValue (s : Values) (i : Nat) (z : Int) : Values := ⟨s.data.set i z⟩

private theorem bind_current (s : Values) (i : Nat) : bindValue s i (s i) = s := by
  by_cases h : i < s.data.length
  · simp [bindValue,Values.get,List.getElem?_eq_getElem h]
  · simp [bindValue,List.set_eq_of_length_le (Nat.le_of_not_gt h)]

/-- The scalar observation is the content of this occurrence at this point.
Linking it to the value operand makes alternatives safe to eliminate. -/
def denote : Values → SpatialFormula → A
  | _, .emp => Connectives.emp
  | s, .pure fact => Connectives.pure (fact.eval s = 1)
  | s, .own i => cell i (s i)
  | s, .pointsTo i z => Connectives.pure (s i = z.eval s) ∗ₙ cell i (z.eval s)
  | s, .existsAt i p => someOf fun v : Int =>
    (Connectives.pure (s i = v) ∗ₙ cell i v) ∗ₙ denote (bindValue s i v) p
  | s, .sep p q => denote s p ∗ₙ denote s q
  | s, .either p q => Connectives.or (denote s p) (denote s q)

def bundle : List Nat → A
  | [] => Connectives.emp
  | i :: ids => cell i (s i) ∗ₙ bundle ids

theorem bundle_append (xs ys : List Nat) :
    bundle cell s (xs ++ ys) = (bundle cell s xs ∗ₙ bundle cell s ys) := by
  induction xs with
  | nil => exact BI.emp_sep.to_eq.symm
  | cons i xs ih => rw [List.cons_append,bundle,bundle,ih,BI.sep_assoc.to_eq]

theorem perm {xs ys : List Nat} (h : xs.Perm ys) :
    bundle cell s xs = bundle cell s ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [bundle,bundle,ih]
  | swap => exact BI.sep_left_comm.to_eq
  | trans _ _ l r => exact l.trans r

variable [Jingle.BIAffine A]

/-- Opening this existential needs no search. Repacking it uses the
current value of the field, so every iteration may choose a new witness. -/
theorem existsAt_eq (i : Nat) (p : SpatialFormula) :
    denote cell s (.existsAt i p) = (cell i (s i) ∗ₙ denote cell s p) := by
  rw [denote]
  have pack : ((Connectives.pure (s i = s i) ∗ₙ cell i (s i)) ∗ₙ
      denote cell (bindValue s i (s i)) p) = (cell i (s i) ∗ₙ denote cell s p) := by
    rw [bind_current,(BI.pure_emp rfl).to_eq,BI.emp_sep.to_eq]
  refine Complete.antisymm (BI.exists_elim fun v => ?_) (Complete.trans ?_ (BI.exists_intro (s i)))
  · refine BI.pure_elim (s i = v) (Complete.trans Jingle.BI.sep_elim_left
      Jingle.BI.sep_elim_left) fun eq => ?_
    subst v
    rw [pack]
  · rw [pack]

theorem facts (p : SpatialFormula) :
    denote cell s p ⊢ₙ Connectives.pure (p.holds s) := by
  induction p with
  | emp | own => exact BI.pure_intro trivial
  | pure => exact Complete.refl
  | pointsTo => exact Jingle.BI.sep_elim_left
  | existsAt i p ih =>
    rw [existsAt_eq]
    exact Complete.trans Jingle.BI.sep_elim_right ih
  | sep p q l r =>
    refine BI.pure_elim (p.holds s) (Complete.trans Jingle.BI.sep_elim_left l) fun hp => ?_
    exact Complete.trans Jingle.BI.sep_elim_right (Complete.trans r (BI.pure_mono fun hq => And.intro hp hq))
  | either p q l r =>
    exact BI.or_elim (Complete.trans l (BI.pure_mono Or.inl)) (Complete.trans r (BI.pure_mono Or.inr))

/-- Under the checked mathematical obligations a view consumes and
returns precisely its footprint. This also proves the reverse direction,
so that a cut cannot silently drop the ability to resume execution. -/
theorem realize {p : SpatialFormula} (ok : p.balanced = true) (valid : p.holds s) :
    denote cell s p = bundle cell s p.keys := by
  induction p with
  | emp => rfl
  | own => exact BI.sep_emp.to_eq.symm
  | pure p => exact (BI.pure_emp valid).to_eq
  | pointsTo i z =>
    change s i = _ at valid
    simp only [denote,Formula.keys,bundle,(BI.pure_emp valid).to_eq,BI.emp_sep.to_eq,BI.sep_emp.to_eq]
    rw [valid]
  | existsAt i p ih =>
    rw [existsAt_eq,Formula.keys,bundle,ih ok valid]
  | sep p q l r =>
    obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp ok
    rw [denote,Formula.keys,bundle_append,l hp valid.1,r hq valid.2]
  | either p q l r =>
    simp only [Formula.balanced,Bool.and_eq_true,decide_eq_true_eq] at ok
    have left := l ok.1.1
    have right := fun h => (r ok.1.2 h).trans (perm cell s ok.2).symm
    refine Complete.antisymm (BI.or_elim ?_ ?_) ?_
    · exact BI.pure_elim _ (facts cell s p) fun h => (left h) ▸ Complete.refl
    · exact BI.pure_elim _ (facts cell s q) fun h => (right h) ▸ Complete.refl
    · rcases valid with h | h
      · rw [Formula.keys,← left h]; exact BI.or_intro_l
      · rw [Formula.keys,← right h]; exact BI.or_intro_r

end

section
open Memory
variable [m : Model]

/-- A missing field has no realizable ownership. The projection lemmas
below require actual fields, in the order in which the formula uses them. -/
def atSlot (addr : Nat → Option Field) (i : Nat) (z : Int) : SpatialProp :=
  match addr i with
  | some f => TypedPlace.cell resources f z
  | none => Connectives.pure False

theorem fields_eq (addr : Nat → Option Field) (s : Values) {ids : List Nat} {xs : Fields}
    (len : xs.length = ids.length) (same : ∀ j i : Nat, ids[j]? = some i → addr i = xs[j]?) :
    fields resources xs (ids.map s.get) =
      (bundle (atSlot addr) s ids ∗ₙ Memory.owns resources Piece.unit) := by
  induction ids generalizing xs with
  | nil =>
    have : xs = [] := by simpa using len
    subst xs
    exact BI.emp_sep.to_eq.symm
  | cons i ids ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      have atX : addr i = some x := same 0 i rfl
      have tail := ih (xs := xs) (by simpa using len) (fun j k h => same (j+1) k h)
      rw [List.map_cons,fields_cons,tail,bundle,BI.sep_assoc.to_eq]
      simp only [atSlot,atX,TypedPlace.cell_eq]

/-- A public formula groups the argument fields in the requested order.
Its implicit frame is exactly the complement of that selection. -/
def declared (xs : Fields) (ids : List Nat) (s : Values) (vs : List Int) :
    Declaration → SpatialProp
  | none => fields resources xs vs
  | some p =>
    let cell := atSlot (fun i => xs[ids.idxOf i]?)
    (denote cell s p ∗ₙ bundle cell s (Declaration.rest ids p)) ∗ₙ
      Memory.owns resources Piece.unit

theorem declared_eq {xs : Fields} {ids : List Nat} {s : Values} {vs : List Int}
    {view : Declaration} {types : List Svr.Rust.ScalarType} {claim : Prop}
    (valid : Declaration.Fits types ids view) (len : xs.length = types.length)
    (ok : Declaration.restrict s claim view) (contents : vs = ids.map s.get) :
    declared xs ids s vs view = fields resources xs vs := by
  cases view with
  | none => rfl
  | some p =>
    obtain ⟨balanced,nd,count,footprint,_⟩ := valid
    let addr := fun i => xs[ids.idxOf i]?
    have same : ∀ j i : Nat, ids[j]? = some i → addr i = xs[j]? := by
      intro j i atJ
      have hi := List.idxOf_lt_length_iff.mpr (List.mem_iff_getElem?.mpr ⟨j,atJ⟩)
      have atI := (List.getElem?_eq_getElem hi).trans (congrArg some (List.getElem_idxOf hi))
      exact congrArg (xs[·]?) ((List.Nodup.getElem?_inj hi nd).mp (atI.trans atJ.symm))
    rw [declared,contents,fields_eq addr s (len.trans count) same,
      ← perm _ _ footprint,bundle_append,realize _ _ balanced ok.2]

end

end Svr.Logic.Spatial.View
