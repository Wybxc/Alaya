import Alaya.Language.Metatheory.Elaboration.Placement

/-! The position checker neither misses a unique explanation nor reports
an ambiguity from two enumerations of the same explanation. No decidable
equality or global lookup is needed on the payloads. -/
namespace Alaya.Language.Congruence.Placement
open Alaya

variable {P : Type} {test : Test P} {x y : Raw} {input : List P} {tree : Tree P}

private def different (a b : Path P) := a.1 ≠ b.1

private theorem direct_pairwise (test : Test P) (x y : Raw) (input : List P) :
    (direct test x y input).Pairwise different := by
  cases input with
  | nil => simp [direct]
  | cons => rw [direct]; split <;> simp

private theorem given_of_direct {a : Path P} (mem : a ∈ direct test x y input) :
    ∃ h, a.1 = .given h := by
  cases input with
  | nil => contradiction
  | cons =>
    rw [direct] at mem
    split at mem
    · cases List.mem_singleton.mp mem
      exact ⟨_, rfl⟩
    · contradiction

/-- Distinguish two different function subtrees first. Once the
function is fixed, the same argument input is used exactly once. -/
theorem paths_distinct (test : Test P) (x y : Raw) (input : List P) :
    (paths test x y input).Pairwise (fun a b => a.1 ≠ b.1) := by
  rw [paths.eq_def]
  split
  · simp
  apply List.pairwise_append.mpr
  refine ⟨direct_pairwise _ _ _ _, ?_, ?_⟩
  · split
    · split
      · rename_i f a g b _ _
        apply List.pairwise_flatMap.mpr
        constructor
        · rintro ⟨l, rest⟩ _
          apply List.pairwise_map.mpr
          apply (paths_distinct test a b rest).imp
          intro _ _ ne eq
          exact ne (Tree.app.inj eq).2
        · apply (paths_distinct test f g input).imp
          intro u v ne t ht s hs eq
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs
          exact ne (Tree.app.inj eq).1
      · simp
    · simp
  · intro u hu v hv eq
    obtain ⟨h, seen⟩ := given_of_direct hu
    rw [eq] at seen
    split at hv
    · split at hv
      · obtain ⟨_, _, mem⟩ := List.mem_flatMap.mp hv
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
        contradiction
      · contradiction
    · contradiction
termination_by sizeOf x

theorem choices_nodup (test : Test P) (x y : Raw) (input : List P) :
    (choices test x y input).Nodup := by
  unfold choices
  split
  · simp
  exact List.pairwise_map.mpr ((paths_distinct test x y input).filter _)

theorem one_iff : select test x y input = .one tree ↔
    input ≠ [] ∧ Fits test x y input tree [] ∧
      ∀ other, Fits test x y input other [] → other = tree := by
  refine ⟨selected, ?_⟩
  rintro ⟨ne, hit, only⟩
  have mem := choices_iff.mpr ⟨ne, hit⟩
  have distinct := choices_nodup test x y input
  have all : ∀ t ∈ choices test x y input, t = tree :=
    fun t h => only t (choices_iff.mp h).2
  apply Count.unique.mpr
  match h : choices test x y input with
  | [] => rw [h] at mem; contradiction
  | [t] => rw [h] at all; rw [all t List.mem_cons_self]
  | t :: u :: more =>
    rw [h] at all distinct
    have eq := (all t List.mem_cons_self).trans
      (all u (List.mem_cons_of_mem _ List.mem_cons_self)).symm
    exact ((List.nodup_cons.mp distinct).1 (by simp [eq])).elim

theorem many_iff : select test x y input = .many ↔
    input ≠ [] ∧ ∃ t u, Fits test x y input t [] ∧ Fits test x y input u [] ∧ t ≠ u := by
  constructor
  · intro h
    have distinct := choices_nodup test x y input
    unfold select at h
    match eq : choices test x y input with
    | [] | [_] => rw [eq] at h; contradiction
    | t :: u :: rest =>
      have left := choices_iff.mp (show t ∈ choices test x y input by simp [eq])
      have right := choices_iff.mp (show u ∈ choices test x y input by simp [eq])
      rw [eq] at distinct
      exact ⟨left.1, t, u, left.2, right.2, fun same =>
        (List.nodup_cons.mp distinct).1 (by simp [same])⟩
  · rintro ⟨ne, _, _, l, r, diff⟩
    exact ambiguous ne l r diff

theorem zero_iff : select test x y input = .zero ↔
    input = [] ∨ ∀ t, ¬ Fits test x y input t [] := by
  by_cases empty : input = []
  · simp [empty, select, choices, Count.ofList]
  simp only [empty, false_or]
  constructor
  · intro h t fit
    have mem := choices_iff.mpr ⟨empty, fit⟩
    unfold select at h
    match eq : choices test x y input with
    | [] => rw [eq] at mem; contradiction
    | [_] | _ :: _ :: _ => rw [eq] at h; contradiction
  · intro none
    unfold select
    match eq : choices test x y input with
    | [] => rfl
    | t :: _ =>
      exact (none t (choices_iff.mp (by rw [eq]; exact List.mem_cons_self)).2).elim

run_meta Alaya.Language.audit [``paths_distinct, ``choices_nodup, ``one_iff, ``many_iff, ``zero_iff]
#print axioms one_iff
#print axioms many_iff
#print axioms zero_iff

end Alaya.Language.Congruence.Placement
