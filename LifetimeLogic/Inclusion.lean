import LifetimeLogic.Realization

/-! Strict lifetime inclusion follows live parent edges. All views in a
chain refer to the same generation. Time passing alone does not discharge
the continuation or remove a permission. -/
namespace LifetimeLogic

variable {ps qs : Permissions} {p q r : Permission} {size id : Nat}

/-- For a well-formed graph the direct lender exists, is ready, and
contains the entire suspended footprint. A shared lender cannot produce
an exclusive child. -/
theorem Forest.parent (graph : Forest size ps) (live : p ∈ ps)
    (edge : p.parent = some token) :
    ∃ q ∈ ps, q.token = token ∧ q.ready = true ∧ p.footprint.Inside q.view ∧
      (q.readOnly = true → p.readOnly = true) := by
  induction ps with
  | nil => contradiction
  | cons head tail ih =>
    rcases List.mem_cons.mp live with rfl | mem
    · rcases graph.1.2.2.2.1 with none | ⟨q,hq,parent,ready,rest⟩
      · simp [none] at edge
      exact ⟨q,List.mem_cons_of_mem _ hq,Option.some.inj (parent.symm.trans edge),ready,rest⟩
    · obtain ⟨q,hq,found⟩ := ih graph.2 mem
      exact ⟨q,List.mem_cons_of_mem _ hq,found⟩

theorem Forest.unique (graph : Forest size ps) (a : p ∈ ps) (b : q ∈ ps)
    (same : p.holder = q.holder) : p = q := by
  induction ps with
  | nil => contradiction
  | cons h t ih =>
    rcases List.mem_cons.mp a with rfl | left <;> rcases List.mem_cons.mp b with rfl | right
    · rfl
    · exact False.elim ((graph.1.2.2.2.2 _ right).2.1 same)
    · exact False.elim ((graph.1.2.2.2.2 _ left).2.1 same.symm)
    · exact ih graph.2 left right

theorem Permitted.sharedOnly {shared off width parent span}
    (ok : Permitted ps shared (some p.holder) off width parent span)
    (graph : Forest size ps) (mem : p ∈ ps) (frozen : p.readOnly = true) :
    shared = true := by
  rcases ok.1 with ⟨bad,_⟩ | ⟨q,hq,eq,_,mode,_⟩
  · contradiction
  obtain rfl := graph.unique mem hq (Option.some.inj eq)
  exact mode frozen

theorem Permitted.unborrowed {holder off width parent span}
    (ok : Permitted ps false holder off width parent span)
    (pos : width > 0) (mem : p ∈ ps) (child : p.parent = parent) :
    p.footprint.overlaps span = false :=
  Bool.eq_false_iff.mpr fun overlap => Bool.noConfusion (ok.2 p mem child pos overlap).1

inductive Included (ps : Permissions) : Permission → Permission → Prop where
  | direct {p q : Permission} : p ∈ ps → q ∈ ps → p.parent = some q.token →
      p.view.Inside q.view → (q.readOnly = true → p.readOnly = true) → Included ps p q
  | trans {p q r : Permission} : Included ps p q → Included ps q r → Included ps p r

namespace Included

theorem lender (graph : Forest size ps) (live : p ∈ ps) (edge : p.parent = some token) :
    ∃ q : Permission, q.token = token ∧ Included ps p q := by
  obtain ⟨q,hq,eq,_,inside,mode⟩ := graph.parent live edge
  have view := (graph.member live).1
  refine ⟨q,eq,.direct live hq (edge.trans (congrArg some eq.symm)) ?_ mode⟩
  exact ⟨Nat.le_trans inside.1 view.1,Nat.le_trans view.2 inside.2⟩

theorem spatial (chain : Included ps p q) :
    p.view.Inside q.view ∧ (q.readOnly = true → p.readOnly = true) := by
  induction chain with
  | direct _ _ _ inside mode => exact ⟨inside,mode⟩
  | trans _ _ l r =>
    exact ⟨⟨Nat.le_trans r.1.1 l.1.1,Nat.le_trans l.1.2 r.1.2⟩,fun h => l.2 (r.2 h)⟩

theorem pending (chain : Included ps p q) :
    ∃ child ∈ ps, child.parent = some q.token := by
  induction chain with
  | direct mem _ edge _ _ => exact ⟨_,mem,edge⟩
  | trans _ _ _ right => exact right

/-- The first child under the ancestor suspends at least the view of
the descendant, even if a returned reference has been narrowed. -/
theorem suspended (chain : Included ps p q) (graph : Forest size ps) :
    ∃ child ∈ ps, child.parent = some q.token ∧ p.view.Inside child.footprint := by
  induction chain with
  | direct mem _ edge _ _ => exact ⟨_,mem,edge,(graph.member mem).1⟩
  | trans left _ _ outer =>
    obtain ⟨child,hc,edge,inside⟩ := outer
    have sub := left.spatial.1
    exact ⟨child,hc,edge,Nat.le_trans inside.1 sub.1,Nat.le_trans sub.2 inside.2⟩

theorem cannotWrite {holder offset width span} (chain : Included ps p q)
    (graph : Forest size ps) (pos : width > 0) (hit : p.view.overlaps span) :
    ¬Permitted ps false holder offset width (some q.token) span := by
  intro write
  obtain ⟨child,mem,parent,lo,hi⟩ := chain.suspended graph
  have disjoint := write.unborrowed pos mem parent
  simp [Span.overlaps] at hit disjoint
  omega

theorem cannotRelease (chain : Included ps p q) (token : q.token = .loan id) :
    Permissions.release ps id ≠ .ok qs := by
  intro release
  obtain ⟨child,mem,parent⟩ := chain.pending
  exact Permissions.no_live_child release child mem (parent.trans (congrArg some token))

end Included
end LifetimeLogic
