import Svr.Semantics.Step
import Svr.Logic.Memory.Fields

/-! An index list names a subcollection of the current frame. Every index
selects an actual address. Distinct indices select disjoint byte regions.
The list need not be contiguous or sorted. -/
namespace Svr.Logic.Memory
open Svr.Semantics Svr.Rust

def Selects {α : Type} (xs : List α) (ids : List Nat) (ys : List α) : Prop :=
  ys.length = ids.length ∧ ∀ j i : Nat, ids[j]? = some i → xs[i]? = ys[j]?

theorem traverse {α β : Type} {xs : List α} {f : α → Option β} {vs : List β} :
    xs.mapM f = some vs ↔ vs.length = xs.length ∧
      ∀ (j : Nat) (x : α), xs[j]? = some x → f x = vs[j]? := by
  induction xs generalizing vs with
  | nil => cases vs <;> simp
  | cons x xs ih =>
    cases vs with
    | nil => simp [Option.bind_eq_some_iff]
    | cons y ys =>
      constructor
      · intro ok
        rw [List.mapM_cons] at ok
        obtain ⟨u,a,later⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨us,b,eq⟩ := Option.bind_eq_some_iff.mp later
        cases eq
        obtain ⟨len,all⟩ := ih.mp b
        refine ⟨by simp [len], ?_⟩
        rintro (_ | j) w e
        · cases e; exact a
        · exact all j w e
      · rintro ⟨n,all⟩
        have head : f x = some y := all 0 x rfl
        have tail : xs.mapM f = some ys := ih.mpr
          ⟨by simpa using n,fun j w e => all (j+1) w e⟩
        simp [head,tail]

variable {h t : Radium.Heap} {xs ys : Fields} {ids : List Nat}

theorem choose_iff : chooseFields xs ids = some ys ↔ Selects xs ids ys := traverse

theorem Selects.subset (p : Selects xs ids ys) : ys ⊆ xs := by
  intro y hy
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
  have len := p.1
  have bound : j < ids.length := by omega
  exact List.mem_iff_getElem?.mpr ⟨ids[j], (p.2 j _ (List.getElem?_eq_getElem bound)).trans
    (List.getElem?_eq_getElem hj)⟩

theorem Selects.atIndex (p : Selects xs ids ys) {i : Nat} (mem : i ∈ ids) :
    xs[i]? = ys[ids.idxOf i]? := by
  have pos := List.idxOf_lt_length_iff.mpr mem
  exact p.2 _ _ (by rw [List.getElem?_eq_getElem pos,List.getElem_idxOf])

theorem Ready.indices (r : Ready h xs) {i j : Nat} {x y : Field} (ne : i ≠ j)
    (a : xs[i]? = some x) (b : xs[j]? = some y) : Apart x y := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp b
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · exact List.pairwise_iff_getElem.mp r.apart i j hi hj lt
  · exact Radium.Region.Apart.symm (List.pairwise_iff_getElem.mp r.apart j i hj hi gt)

theorem Selects.ready (p : Selects xs ids ys) (a : Ready h xs) (unique : ids.Nodup) :
    Ready h ys := by
  refine ⟨fun x hx => a.valid _ (p.subset hx), List.pairwise_iff_getElem.mpr ?_⟩
  intro i j hi hj lt
  have len := p.1
  have u : i < ids.length := by omega
  have v : j < ids.length := by omega
  refine a.indices (i := ids[i]) (j := ids[j]) ?_ ?_ ?_
  · exact fun e => Nat.ne_of_lt lt (unique.getElem_inj.mp e)
  · exact (p.2 i _ (List.getElem?_eq_getElem u)).trans (List.getElem?_eq_getElem hi)
  · exact (p.2 j _ (List.getElem?_eq_getElem v)).trans (List.getElem?_eq_getElem hj)

theorem Selects.other (p : Selects xs ids ys) (a : Ready h xs) {i : Nat}
    {x : Field} (atX : xs[i]? = some x) (outside : i ∉ ids) :
    ∀ y ∈ ys, Apart y x := by
  intro y hy
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
  have len := p.1
  have bound : j < ids.length := by omega
  refine a.indices (i := ids[j]) (j := i) (fun eq => outside (eq ▸ List.getElem_mem bound)) ?_ atX
  exact (p.2 j _ (List.getElem?_eq_getElem bound)).trans (List.getElem?_eq_getElem hj)

theorem Selects.restore (p : Selects xs ids ys) (a : Ready h xs)
    (fields : Ready t ys) (preserve : KeepsOn h t xs ys) : Ready t xs := by
  refine ⟨?_,a.apart⟩
  intro x hx
  obtain ⟨i,atX⟩ := List.mem_iff_getElem?.mp hx
  by_cases mem : i ∈ ids
  · exact fields.valid x (List.mem_iff_getElem?.mpr ⟨_,(p.atIndex mem).symm.trans atX⟩)
  · exact (preserve x hx (p.other a atX mem) (a.valid x hx)).1

theorem slice {α : Type} (xs : List α) (i n : Nat) (bounded : i+n ≤ xs.length) :
    Selects xs (List.range' i n) ((xs.drop i).take n) := by
  refine ⟨by simp; omega, ?_⟩
  intro j x eq
  have bound := (List.getElem?_eq_some_iff.mp eq).choose
  simp only [List.length_range'] at bound
  rw [List.getElem?_range' bound] at eq
  simp [← Option.some.inj eq, bound]

theorem selectTypes {ts : List ScalarType} (same : xs.map Field.type = ts)
    {us : List ScalarType} (sel : Selects ts ids us) :
    ∃ ys, Selects xs ids ys ∧ ys.map Field.type = us := by
  subst ts
  induction ids generalizing us with
  | nil =>
    have : us = [] := by simpa using sel.1
    subst us
    exact ⟨[],⟨rfl,by simp⟩,rfl⟩
  | cons i ids ih =>
    cases us with
    | nil => cases sel.1
    | cons u us =>
      have head : (xs.map Field.type)[i]? = some u := sel.2 0 i rfl
      rw [List.getElem?_map] at head
      obtain ⟨x,atX,rfl⟩ := Option.map_eq_some_iff.mp head
      obtain ⟨ys,p,rfl⟩ := ih (us := us)
        ⟨by simpa using sel.1,fun j n e => sel.2 (j+1) n e⟩
      refine ⟨x :: ys, ⟨by simp [p.1],?_⟩,rfl⟩
      rintro (_|j) n e
      · cases e; exact atX
      · exact p.2 j n e

end Svr.Logic.Memory
