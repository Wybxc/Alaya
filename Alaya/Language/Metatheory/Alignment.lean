import Alaya.Language.Checking.Intent

/-! Check the order translation at the boundary between the independent
requirement interpreter and the actual planner. -/
namespace Alaya.Language.Intent

/-- Distinct names prevent a single planner job being used twice. -/
private theorem perm_by_key {α : Type} {xs ys : List α} (key : α → String)
    (unique : (xs.map key).Nodup) (size : xs.length = ys.length)
    (present : ∀ x ∈ xs, x ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero size.symm
    exact .nil
  | cons x xs ih =>
    obtain ⟨left,right,rfl⟩ := List.append_of_mem (present x (.head _))
    rw [List.map_cons, List.nodup_cons] at unique
    apply List.perm_cons_append_cons x
    refine ih unique.2 ?_ ?_
    · simp at size ⊢
      omega
    intro y mem
    have there := present y (.tail _ mem)
    rw [List.mem_append, List.mem_cons] at there
    rcases there with h | rfl | h
    · exact List.mem_append_left _ h
    · exact (unique.1 (List.mem_map.mpr ⟨_,mem,rfl⟩)).elim
    · exact List.mem_append_right _ h

variable {jobs : Array Obligation} {e : Requirement} {pair : Nat × Obligation}

theorem located (ok : locate jobs e = .ok pair) :
    (pair.2, pair.1) ∈ jobs.toList.zipIdx ∧
    pair.2.path = e.name ∧ e = Requirement.ofJob pair.2 := by
  unfold locate at ok
  split at ok
  · rename_i o index found
    split at ok
    · rename_i eq
      change Except.ok (ε := String) (index, o) = _ at ok
      cases ok
      have path := List.find?_some found
      exact ⟨List.mem_of_find?_eq_some found, eq_of_beq path, eq⟩
    · contradiction
  · contradiction

private theorem collect {required : List Requirement} {pairs : List (Nat × Obligation)}
    (ok : required.mapM (locate jobs) = .ok pairs) :
    required = (pairs.map Prod.snd).map Requirement.ofJob ∧
    (pairs.map Prod.snd).map Obligation.path = required.map Requirement.name ∧
    ∀ p ∈ pairs, (p.2, p.1) ∈ jobs.toList.zipIdx := by
  induction required generalizing pairs with
  | nil =>
    change Except.ok (ε := String) [] = .ok pairs at ok
    cases ok
    simp
  | cons e es ih =>
    rw [List.mapM_cons] at ok
    cases h : locate jobs e with
    | error => rw [h] at ok; contradiction
    | ok pair =>
      cases t : es.mapM (locate jobs) with
      | error => rw [h,t] at ok; contradiction
      | ok rest =>
        rw [h,t] at ok
        change Except.ok (ε := String) (pair :: rest) = .ok pairs at ok
        cases ok
        obtain ⟨next, path, matchHead⟩ := located h
        obtain ⟨tailEq, paths, mem⟩ := ih t
        refine ⟨by simp only [List.map_cons, matchHead, tailEq], ?_, ?_⟩
        · simp only [List.map_cons, path, paths]
        · intro p member
          rcases List.mem_cons.mp member with rfl | found
          · exact next
          · exact mem _ found

/-- The exact source list, the original positions used to name the
installed proofs, and a permutation of every job supplied to align. -/
theorem aligned {r : Registry} {p : Program} {pairs : List (Nat × Obligation)}
    (ok : align r p jobs = .ok pairs) :
    schedule r p = .ok ((pairs.map Prod.snd).map Requirement.ofJob) ∧
    (∀ o ∈ pairs.map Prod.snd, o.path = o.claim.name) ∧
    ((pairs.map Prod.snd).map Obligation.path).Nodup ∧
    (pairs.map Prod.snd).Perm jobs.toList ∧
    ∀ pair ∈ pairs, (pair.2, pair.1) ∈ jobs.toList.zipIdx := by
  unfold align at ok
  cases h : schedule r p with
  | error => rw [h] at ok; contradiction
  | ok required =>
    rw [h] at ok
    simp only [Bind.bind, Except.bind] at ok
    split at ok
    · rename_i same
      split at ok
      · rename_i unique
        obtain ⟨req, paths, mem⟩ := collect ok
        have ids : ((pairs.map Prod.snd).map Obligation.path).Nodup := paths.symm ▸ unique
        refine ⟨congrArg _ req, ?_, ids, perm_by_key _ ids ?_ ?_, mem⟩
        · rw [req, List.map_map (l := pairs.map Prod.snd)] at paths
          exact List.map_eq_map_iff.mp paths
        · change _ = jobs.size
          simp only [eq_of_beq same, req, List.length_map]
        · intro o member
          obtain ⟨a, hin, rfl⟩ := List.mem_map.mp member
          have present := List.mem_map_of_mem (f := Prod.fst) (mem a hin)
          rw [List.zipIdx_map_fst] at present
          exact present
      · contradiction
    · contradiction

private def rebuild (e : Requirement) : Obligation :=
  ⟨e.site,e.name,e.role,e.solver,e.facts,e.claim,e.authored⟩

private theorem restore {xs : List Obligation}
    (named : ∀ o ∈ xs, o.path = o.claim.name) :
    (xs.map Requirement.ofJob).map rebuild = xs := by
  rw [List.map_map]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id ..)
  intro o here
  have eq := named o here
  change Obligation.mk o.site o.claim.name o.role o.solver o.facts o.claim o.authored = o
  rw [← eq]

/-- Alignment against a given well-named source account recovers
exactly that list, including each authored proof and its search palette. -/
theorem matches_source {r : Registry} {p : Program}
    {pairs : List (Nat × Obligation)} {expected : List Obligation}
    (source : schedule r p = .ok (expected.map Requirement.ofJob))
    (named : ∀ o ∈ expected, o.path = o.claim.name)
    (ok : align r p jobs = .ok pairs) :
    pairs.map Prod.snd = expected ∧ expected.Perm jobs.toList ∧
    (expected.map Obligation.path).Nodup := by
  obtain ⟨same, keys, distinct, perm, _⟩ := aligned ok
  have eq := congrArg (List.map rebuild) (Except.ok.inj (same.symm.trans source))
  rw [restore keys, restore named] at eq
  exact ⟨eq, eq ▸ perm, eq ▸ distinct⟩

private theorem unique_key {xs : List Obligation}
    (names : (xs.map Obligation.path).Nodup)
    {a b : Obligation} (ha : a ∈ xs) (hb : b ∈ xs) (same : a.path = b.path) :
    a = b := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at names
    rcases List.mem_cons.mp ha with rfl | l <;>
      rcases List.mem_cons.mp hb with rfl | r
    · rfl
    · exact (names.1 (List.mem_map.mpr ⟨_,r,same.symm⟩)).elim
    · exact (names.1 (List.mem_map.mpr ⟨_,l,same⟩)).elim
    · exact ih names.2 l r

private theorem locate_member {o : Obligation}
    (unique : (jobs.toList.map Obligation.path).Nodup)
    (named : o.path = o.claim.name) (here : o ∈ jobs.toList) :
    ∃ i, locate jobs (Requirement.ofJob o) = .ok (i, o) := by
  have member : o ∈ jobs.toList.zipIdx.map Prod.fst := by
    rw [List.zipIdx_map_fst]
    exact here
  obtain ⟨a, ain, fa⟩ := List.mem_map.mp member
  unfold locate
  cases h : jobs.toList.zipIdx.find? (fun (q,_) => q.path == (Requirement.ofJob o).name) with
  | some pair =>
    obtain ⟨found,i⟩ := pair
    have hr := List.mem_map_of_mem (f := Prod.fst) (List.mem_of_find?_eq_some h)
    rw [List.zipIdx_map_fst] at hr
    have test := List.find?_some h
    have same : found.path = o.claim.name := eq_of_beq test
    have eq : found = o := unique_key unique hr here (same.trans named.symm)
    subst found
    exact ⟨i, by simp; rfl⟩
  | none =>
    have absent := List.find?_eq_none.mp h a ain
    obtain ⟨x,i⟩ := a
    change x = o at fa
    subst x
    simp [named, Requirement.ofJob] at absent

private theorem locate_all {xs : List Obligation}
    (unique : (jobs.toList.map Obligation.path).Nodup)
    (named : ∀ o ∈ xs, o.path = o.claim.name) (inside : ∀ o ∈ xs, o ∈ jobs.toList) :
    ∃ pairs, (xs.map Requirement.ofJob).mapM (locate jobs) = .ok pairs := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons o rest ih =>
    obtain ⟨i, step⟩ := locate_member unique (named o (.head _)) (inside o (.head _))
    obtain ⟨tail, later⟩ := ih (fun q h => named q (.tail _ h)) (fun q h => inside q (.tail _ h))
    refine ⟨(i,o) :: tail, ?_⟩
    rw [List.map_cons, List.mapM_cons, step, later]
    rfl

/-- For a fixed well-named source account, the actual alignment pass
succeeds exactly for a permutation of all its jobs with unique paths. -/
theorem align_iff {r : Registry} {p : Program} {expected : List Obligation}
    (source : schedule r p = .ok (expected.map Requirement.ofJob))
    (named : ∀ o ∈ expected, o.path = o.claim.name) :
    (∃ pairs, align r p jobs = .ok pairs) ↔
      expected.Perm jobs.toList ∧ (expected.map Obligation.path).Nodup := by
  constructor
  · rintro ⟨pairs,ok⟩
    exact (matches_source source named ok).2
  rintro ⟨perm,unique⟩
  have nd := unique.perm (perm.map Obligation.path)
  have keys : ((expected.map Requirement.ofJob).map Requirement.name).Nodup := by
    rw [List.map_map, ← List.map_congr_left (f := Obligation.path)
      (g := Requirement.name ∘ Requirement.ofJob) named]
    exact unique
  have size : jobs.size = (expected.map Requirement.ofJob).length := by
    rw [List.length_map]
    exact perm.length_eq.symm
  obtain ⟨pairs, found⟩ := locate_all (jobs := jobs) nd named
    (fun _ mem => perm.mem_iff.mp mem)
  refine ⟨pairs, ?_⟩
  rw [align, source]
  simp only [Bind.bind, Except.bind, size, beq_self_eq_true, ite_true, keys]
  exact found

end Alaya.Language.Intent
