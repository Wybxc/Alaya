import Alaya.Language.Metatheory.Elaboration.PlacementComplete

/-! A table keyed by the number of source reasons consumed. An absent
key is zero. Keep the assigned endpoint pairs and payloads only while a
key is unique. Nothing here asks whether a payload proves its claim. -/
namespace Alaya.Language.Congruence.Placement
open Alaya

variable {P : Type} {α β : Type}

namespace Count

def map (f : α → β) : Count α → Count β
  | .zero => .zero
  | .one x => .one (f x)
  | .many => .many

theorem map_merge (f : α → β) (l r : Count α) :
    map f (merge l r) = merge (map f l) (map f r) := by
  cases l <;> cases r <;> rfl

theorem interchange (a b c d : Count α) :
    merge (merge a b) (merge c d) = merge (merge a c) (merge b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem merge_zero (c : Count α) : merge c .zero = c := by cases c <;> rfl

theorem merge_assoc (a b c : Count α) :
    merge (merge a b) c = merge a (merge b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem map_ofList (f : α → β) (xs : List α) :
    map f (ofList xs) = ofList (xs.map f) := by
  match xs with
  | [] | [_] | _ :: _ :: _ => rfl

end Count

abbrev Frontier (P : Type) := Nat → Count (List (Reason P))

namespace Frontier

def empty : Frontier P := fun _ => .zero
def single (i : Nat) (prev : List (Reason P)) : Frontier P :=
  fun j => if j = i then .one prev else .zero
def join (l r : Frontier P) : Frontier P := fun i => (l i).merge (r i)

theorem join_empty (l : Frontier P) : join l empty = l :=
  funext fun i => Count.merge_zero (l i)

/-- Assign a matching reason to the whole change and advance one slot. -/
def advance (test : Test P) (input : List P) (x y : Raw) (before : Frontier P) : Frontier P
  | 0 => .zero
  | i + 1 =>
    match input.drop i with
    | [] => .zero
    | h :: _ =>
      if test.fits h x y then (before i).map (· ++ [⟨x, y, h⟩]) else .zero

/-- Stop exactly the matching rigid slots. Like the Rust loop, this
lets an exhausted slot try to descend. It cannot explain a change. -/
def keep (test : Test P) (input : List P) (x y : Raw) (before : Frontier P) : Frontier P :=
  fun i => if input.drop i = [] ∨ descend test x y (input.drop i) then before i else .zero

def align (test : Test P) (input : List P) (x y : Raw) (before : Frontier P) : Frontier P :=
  if x = y then before
  else join (advance test input x y before)
    (match x, y with
    | .app f a, .app g b =>
      align test input a b (align test input f g (keep test input x y before))
    | _, _ => empty)
termination_by structural x

variable (test : Test P) (input : List P) (x y : Raw)

private theorem advance_empty : advance test input x y empty = empty := by
  funext j
  cases j with
  | zero => rfl
  | succ i =>
    rw [advance]
    split
    · rfl
    · split <;> rfl

private theorem keep_empty : keep test input x y empty = empty := by
  funext j
  simp [keep, empty]

theorem align_empty (x y : Raw) : align test input x y empty = empty := by
  rw [align.eq_def]
  split
  · rfl
  rw [advance_empty]
  split
  · rename_i f a g b _
    rw [keep_empty, align_empty f g, align_empty a b]
    rfl
  · rfl
termination_by sizeOf x

private theorem advance_join (l r : Frontier P) :
    advance test input x y (join l r) = join (advance test input x y l) (advance test input x y r) := by
  funext j
  cases j with
  | zero => rfl
  | succ i =>
    simp only [join, advance]
    cases input.drop i with
    | nil => rfl
    | cons =>
      simp only
      split
      · exact Count.map_merge _ _ _
      · rfl

private theorem keep_join (l r : Frontier P) :
    keep test input x y (join l r) = join (keep test input x y l) (keep test input x y r) := by
  funext j
  simp only [keep, join]
  split <;> rfl

theorem align_join (x y : Raw) (l r : Frontier P) :
    align test input x y (join l r) = join (align test input x y l) (align test input x y r) := by
  rw [align.eq_def, align.eq_def test input x y l, align.eq_def test input x y r]
  split
  · rfl
  rw [advance_join]
  split
  · rename_i f a g b _
    rw [keep_join, align_join f g, align_join a b]
    exact funext fun _ => Count.interchange _ _ _ _
  · rw [join_empty, join_empty, join_empty]
termination_by sizeOf x

def collect (f : α → Frontier P) : List α → Frontier P
  | [] => empty
  | a :: rest => join (f a) (collect f rest)

private theorem collect_append (f : α → Frontier P) (as bs : List α) :
    collect f (as ++ bs) = join (collect f as) (collect f bs) := by
  induction as with
  | nil => rfl
  | cons a more ih =>
    rw [List.cons_append, collect, ih, collect]
    exact funext fun _ => (Count.merge_assoc _ _ _).symm

private theorem collect_map (f : α → Frontier P) (g : β → α) (xs : List β) :
    collect f (xs.map g) = collect (fun v => f (g v)) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons, collect, ih]; rfl

private theorem collect_flatMap (f : α → Frontier P) (g : β → List α) (xs : List β) :
    collect f (xs.flatMap g) = collect (fun v => collect f (g v)) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [List.flatMap_cons, collect_append, ih]; rfl

private theorem collect_congr {f g : α → Frontier P} {xs : List α}
    (same : ∀ a ∈ xs, f a = g a) : collect f xs = collect g xs := by
  induction xs with
  | nil => rfl
  | cons a more ih =>
    rw [collect, collect, same a List.mem_cons_self,
      ih (fun _ h => same _ (List.mem_cons_of_mem _ h))]

private theorem align_collect (f : α → Frontier P) (xs : List α) :
    align test input x y (collect f xs) =
      collect (fun v => align test input x y (f v)) xs := by
  induction xs with
  | nil => exact align_empty _ _ _ _
  | cons _ _ ih => rw [collect, align_join, ih]; rfl

/-- Retain the exact list of changed pairs, including the original
source payload. An emitted path ends at its consumed source position. -/
def emit (i : Nat) (prev : List (Reason P)) (path : Path P) : Frontier P :=
  single (i + path.1.reasons.length) (prev ++ path.1.reasons)

private theorem advance_single (i : Nat) (prev : List (Reason P)) :
    advance test input x y (single i prev) =
      collect (emit i prev) (direct test x y (input.drop i)) := by
  funext j
  cases j with
  | zero =>
    cases input.drop i with
    | nil => rfl
    | cons =>
      rw [direct]
      split
      · rw [collect, collect, join_empty]; rfl
      · rfl
  | succ j =>
    rw [advance]
    by_cases eq : j = i
    · subst j
      cases input.drop i with
      | nil => rfl
      | cons =>
        simp only [direct]
        split
        · rw [collect, collect, join_empty]
          simp [single, emit, Tree.reasons, Count.map]
        · rfl
    · have zero : single i prev j = .zero := ite_eq_right eq
      rw [zero]
      suffices h : collect (emit i prev) (direct test x y (input.drop i)) (j + 1) = .zero by
        rw [h]
        split
        · rfl
        · split <;> rfl
      cases input.drop i with
      | nil => rfl
      | cons =>
        rw [direct]
        split
        · rw [collect, collect, join_empty]
          simp [single, emit, Tree.reasons, eq]
        · rfl

private theorem keep_single (i : Nat) (prev : List (Reason P)) :
    keep test input x y (single i prev) =
      if input.drop i = [] ∨ descend test x y (input.drop i) then single i prev else empty := by
  funext j
  by_cases eq : j = i
  · subst j
    simp only [keep]
    split <;> rfl
  · split <;> simp [keep, single, eq, empty]

/-- A changed node cannot pass an exhausted slot on either branch.
The executable loop need not special-case exhaustion before descent. -/
private theorem exhausted (x y : Raw) (i : Nat) (prev : List (Reason P))
    (done : input.drop i = []) (ne : x ≠ y) :
    align test input x y (single i prev) = empty := by
  rw [align.eq_def, ite_eq_right ne, advance_single, done, direct, collect]
  split
  · rename_i f a g b
    rw [keep_single, ite_eq_left (Or.inl done)]
    by_cases ef : f = g
    · subst g
      have diff : a ≠ b := fun h => ne (by rw [h])
      rw [align.eq_def test input f f, ite_eq_left rfl, exhausted a b i prev done diff]
      rfl
    · rw [exhausted f g i prev done ef, align_empty]
      rfl
  · rfl
termination_by sizeOf x

private theorem rest_at {i : Nat} {l : Tree P} {rest : List P}
    (mem : (l, rest) ∈ paths test x y (input.drop i)) :
    input.drop (i + l.reasons.length) = rest := by
  have used := (fit_of_member mem).exact.2.2
  rw [← List.drop_drop, ← used, ← List.length_map (f := Reason.evidence) (as := l.reasons)]
  exact List.drop_left

/-- Each complete table entry is the compressed enumeration, even at
an intermediate application and after an arbitrary fixed prefix. -/
theorem align_single (x y : Raw) (i : Nat) (prev : List (Reason P)) :
    align test input x y (single i prev) =
      collect (emit i prev) (paths test x y (input.drop i)) := by
  rw [paths.eq_def]
  split
  · rename_i eq
    rw [align.eq_def, ite_eq_left eq, collect, collect, join_empty]
    simp [emit, Tree.reasons]
  · rename_i ne
    by_cases done : input.drop i = []
    · rw [exhausted test input x y i prev done ne, done]
      rfl
    rw [align.eq_def, ite_eq_right ne, advance_single, collect_append]
    apply congrArg (join _)
    split
    · rename_i f a g b
      rw [keep_single]
      split
      · rename_i down
        have can := down.resolve_left done
        rw [ite_eq_left can, align_single f g, align_collect, collect_flatMap]
        apply collect_congr
        rintro ⟨l, mid⟩ mem
        simp only [emit]
        rw [align_single a b, rest_at test input f g mem, collect_map]
        apply collect_congr
        rintro ⟨r, last⟩ _
        simp [emit, Tree.reasons, Nat.add_assoc, List.append_assoc]
      · rename_i stop
        have no : ¬ descend test (.app f a) (.app g b) (input.drop i) = true :=
          fun h => stop (Or.inr h)
        rw [ite_eq_right no, align_empty, align_empty]
        rfl
    · rename_i notApp
      split
      · split
        · exact (notApp _ _ _ _ rfl rfl).elim
        · rfl
      · rfl
termination_by sizeOf x

private theorem emit_at {t : Tree P} {rest : List P} (hit : Fits test x y input t rest) :
    emit 0 [] (t, rest) input.length =
      if rest.isEmpty then .one t.reasons else .zero := by
  have len := congrArg List.length hit.exact.2.2
  simp only [List.length_map, List.length_append] at len
  cases rest with
  | nil => simp [emit, single, ← len]
  | cons h more =>
    have diff : input.length ≠ t.reasons.length := by simp only [List.length_cons] at len; omega
    simp [emit, single, diff]

private theorem final_slot (xs : List (Path P))
    (valid : ∀ p ∈ xs, Fits test x y input p.1 p.2) :
    collect (emit 0 []) xs input.length =
      Count.ofList (((xs.filter fun p => p.2.isEmpty).map Prod.fst).map Tree.reasons) := by
  induction xs with
  | nil => rfl
  | cons path more ih =>
    obtain ⟨t, rest⟩ := path
    rw [collect, join, emit_at test input x y (valid _ List.mem_cons_self),
      ih (fun p h => valid _ (List.mem_cons_of_mem _ h)), List.filter_cons]
    split
    · rw [List.map_cons, List.map_cons, ← List.singleton_append, Count.alternatives]
      rfl
    · rfl

/-- Start with an empty prefix, requiring at least one written reason.
Read only the slot consuming the entire list. -/
def result (test : Test P) (x y : Raw) (input : List P) : Count (List (Reason P)) :=
  if input.isEmpty then .zero else align test input x y (single 0 []) input.length

theorem result_eq : result test x y input = Count.map Tree.reasons (select test x y input) := by
  unfold result select choices
  split
  · rfl
  rw [align_single, List.drop_zero, Count.map_ofList]
  apply final_slot test input x y
  rintro ⟨t, rest⟩ mem
  exact fit_of_member mem

section
variable {test : Test P} {x y : Raw} {input : List P} {rs : List (Reason P)}

theorem none_iff : result test x y input = .zero ↔
    input = [] ∨ ∀ t, ¬ Fits test x y input t [] := by
  rw [result_eq, ← zero_iff]
  cases select test x y input <;> simp [Count.map]

theorem ambiguous_iff : result test x y input = .many ↔
    input ≠ [] ∧ ∃ t u, Fits test x y input t [] ∧ Fits test x y input u [] ∧ t ≠ u := by
  rw [result_eq, ← many_iff]
  cases select test x y input <;> simp [Count.map]

theorem unique_iff : result test x y input = .one rs ↔
    input ≠ [] ∧ ∃ t, Fits test x y input t [] ∧ t.reasons = rs ∧
      ∀ u, Fits test x y input u [] → u = t := by
  rw [result_eq]
  constructor
  · intro ok
    cases h : select test x y input with
    | zero | many => rw [h] at ok; contradiction
    | one t =>
      obtain ⟨ne, fit, only⟩ := selected h
      rw [h] at ok
      exact ⟨ne, t, fit, Count.one.inj ok, only⟩
  · rintro ⟨ne, t, fit, rfl, only⟩
    rw [one_iff.mpr ⟨ne, fit, only⟩]
    rfl

theorem recovered (ok : result test x y input = .one rs) :
    rs.map Reason.evidence = input ∧
      ∃ t, recover x y rs = some t ∧ Fits test x y input t [] ∧ t.reasons = rs := by
  obtain ⟨ne, t, fit, rfl, only⟩ := unique_iff.mp ok
  obtain ⟨found, ids, _⟩ := unique_recovery (one_iff.mpr ⟨ne, fit, only⟩)
  exact ⟨ids, t, found, fit, rfl⟩

/-- Placement recovers the intended equality only conditional on the
individual evidence obligations. No assumption that a hole is true. -/
theorem denote {s : Signature} {n : Nat} {Γ : Ctx s n} {a : Ty s.types n}
    (I : Interpretation s) (η : TyEnv n) (ρ : Env I η Γ)
    (types : (s.types.map TypeDecl.id).Nodup) (consts : (s.consts.map Decl.id).Nodup)
    (u v : Term s n Γ a) (ok : result test u.erase v.erase input = .one rs)
    (facts : ∀ r ∈ rs, Holds I η ρ r) :
    Alaya.denote I η ρ u = Alaya.denote I η ρ v := by
  obtain ⟨_, t, found, _⟩ := recovered ok
  exact denote_eq I η ρ types consts u v _ found facts

end

run_meta Alaya.Language.audit [``align_empty, ``align_join, ``align_single, ``result_eq, ``none_iff,
  ``ambiguous_iff, ``unique_iff, ``recovered, ``denote]
#print axioms result_eq
#print axioms unique_iff
#print axioms recovered
#print axioms denote

end Frontier

end Alaya.Language.Congruence.Placement
