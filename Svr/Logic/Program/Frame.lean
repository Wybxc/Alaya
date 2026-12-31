import Svr.Logic.Program.Function
import Svr.Logic.Program.Context

/-! Temporarily expose owned memory at an open instruction. The weaker stack
claim admits exactly the new assets alongside the caller's original frame.
Both updates preserve every compatible fragment, including heap authority. -/

namespace Svr.Logic.Spatial
open Svr.Semantics Memory Noel Ghost Jingle.Std
open scoped Noel.Logic

def grant (F : Footprint) (p : Piece) : Footprint := fun a => F a ∨ p.mem (.asset a)

/-- The exposed piece is disjoint from the caller's frame. Every claim it
contains must conflict with a second occurrence of itself. -/
structure Exposable (F : Footprint) (h : Radium.Heap) (p : Piece) : Prop where
  valid : Piece.Valid h p
  assets : ∀ c, p.mem c → ∃ a, c = .asset a ∧ ¬a.apart a
  external : ∀ a, F a → p.allows (.asset a)

namespace Exposable
variable {F : Footprint} {p : Piece} {h t : Radium.Heap}

theorem intact (ok : Exposable F h p) (safe : Intact F h) : Intact (grant F p) h := by
  intro a ha
  exact ha.elim (safe a) (ok.valid.2 (.asset a))

private theorem release (ok : Exposable F h p) :
    Changes (executing h F) ((executing h (grant F p)).join p) := by
  intro rest v
  change ∃ u, Piece.Valid u (((executing h (grant F p)).join p).join rest)
  obtain ⟨u,hu⟩ := v
  change Piece.Valid u ((executing h F).join rest) at hu
  obtain ⟨eq,valid,dis⟩ := Piece.valid_join.mp hu
  obtain rfl : u = h := Piece.valid_single.mp eq
  refine ⟨u,Piece.valid_join.mpr ⟨Piece.valid_join.mpr
    ⟨Piece.valid_single.mpr rfl,ok.valid,?_⟩,valid,Piece.join_disjoint.mpr ⟨?_,?_⟩⟩⟩
  · intro c hc
    obtain ⟨a,rfl,_⟩ := ok.assets _ hc
    exact Piece.single_allows.mpr (Or.inr hc)
  · intro c hc
    have allow := Piece.single_allows.mp (dis c hc)
    apply Piece.single_allows.mpr
    cases c with
    | authority => trivial
    | stack => exact False.elim allow
    | asset => exact Or.inl allow
  · intro c hc
    have allow := Piece.single_allows.mp (dis c hc)
    cases c with
    | authority =>
      intro d hd
      obtain ⟨a,rfl,_⟩ := ok.assets _ hd
      trivial
    | stack => exact False.elim allow
    | asset a => exact ok.external a allow

private theorem reclaim (ok : Exposable F h p) :
    Changes ((executing t (grant F p)).join p) (executing t F) := by
  intro rest v
  obtain ⟨u,hu⟩ := v
  change Piece.Valid u (((executing t (grant F p)).join p).join rest) at hu
  obtain ⟨bundle,valid,dis⟩ := Piece.valid_join.mp hu
  obtain ⟨eq,_⟩ := Piece.valid_join.mp bundle
  obtain ⟨guard,apart⟩ := Piece.join_disjoint.mp dis
  have same : u = t := Piece.valid_single.mp eq
  refine ⟨u,Piece.valid_join.mpr ⟨Piece.valid_single.mpr same,valid,?_⟩⟩
  intro c hc
  have allow := Piece.single_allows.mp (guard c hc)
  apply Piece.single_allows.mpr
  cases c with
  | authority => trivial
  | stack => exact False.elim allow
  | asset a =>
    rcases (show grant F p a from allow) with hf | hp
    · exact hf
    · obtain ⟨_,e,exclusive⟩ := ok.assets _ hp
      cases e
      exact False.elim (exclusive (apart _ hc _ hp))

variable [Model] {gs : Accounts}

theorem expose (ok : Exposable F h p) :
    owns F h gs ⊢ₙ BasicUpdate.upd (owns (grant F p) h gs ∗ₙ Memory.owns resources p) := by
  unfold owns
  refine Complete.trans (BI.sep_mono_left (own_update heapName ok.release))
    (Complete.trans BasicUpdate.frame_right (BasicUpdate.mono ?_))
  change Memory.owns resources ((executing h (grant F p)).join p) ∗ₙ _ ⊢ₙ _
  rw [← Memory.owns_join]
  exact BI.sep_right_comm.mp

theorem collect (ok : Exposable F h p) :
    owns (grant F p) t gs ∗ₙ Memory.owns resources p ⊢ₙ BasicUpdate.upd (owns F t gs) := by
  unfold owns
  refine Complete.trans BI.sep_right_comm.mp ?_
  rw [Memory.owns_join]
  exact Complete.trans (BI.sep_mono_left (own_update heapName ok.reclaim)) BasicUpdate.frame_right

end Exposable

/-- Keep the exposed assertion across an arbitrary open computation. The
postcondition and audit trace must still be delivered for every result. -/
theorem Triple.frame {scope : Scope} {F : Footprint} {c : Machine} {gs : Accounts} {post : Outcome}
    {p : Piece} (ok : Exposable F c.heap p) (run : Triple (grant F p) c gs post scope) :
    Triple F c gs post scope := by
  refine run.cut ?_
  intro m
  refine Complete.trans ok.expose (BasicUpdate.mono ?_)
  exact Alaya.BI.prepare (r := Memory.owns resources p) Complete.refl (fun _ => ok.collect)

/-- Positive-width cells supply exclusive claims. The field values come
from the initialized part of the actual frame. -/
private theorem cells {xs : Fields} {vs : List Int} {c : Claim}
    (mem : (Piece.fields xs vs).mem c) :
    ∃ x ∈ xs, ∃ v, c = .asset (typed x v) := by
  induction xs generalizing vs with
  | nil => cases vs <;> cases mem
  | cons x xs ih =>
    cases vs with
    | nil => cases mem
    | cons v vs =>
      rcases mem with a | rest
      · exact ⟨x,List.mem_cons_self,v,a⟩
      · obtain ⟨y,hy,w,eq⟩ := ih rest
        exact ⟨y,List.mem_cons_of_mem _ hy,w,eq⟩

theorem fieldView {xs : Fields} {vs : List Int} {F : Footprint} {h : Radium.Heap}
    (ready : Ready h xs) (stored : loadFields h xs = some vs)
    (positive : ∀ x ∈ xs, 0 < x.type.layout.size)
    (apart : External F xs) : Exposable F h (.fields xs vs) := by
  refine ⟨valid_fields.mpr ⟨ready,stored⟩,?_,?_⟩
  · intro c mem
    obtain ⟨x,hx,v,rfl⟩ := cells mem
    refine ⟨_,rfl,?_⟩
    have size : 0 < x.region.layout.size := positive x hx
    change ¬x.region.Apart x.region
    simp [Radium.Region.Apart]
    omega
  · intro a ha
    exact (fields_allow (Memory.traverse.mp stored).1.symm a).mpr (apart a ha)

/-- The complete partition submitted at a call. Lent indices are in ABI
order. Other projected fields remain with the suspended continuation. -/
structure Partition where
  lent : List Nat
  kept : List Nat
  deriving Lean.ToExpr

def Partition.Fits (p : Partition) (b : Body) (c : Control) (d : Delivery) : Prop :=
  p.lent = d.loans ∧ p.kept.Nodup ∧
  ∀ i ∈ p.kept, i ∉ p.lent ∧ i ∈ c.storage.initialized ∧
    (b.fields[i]?.any (fun t => t.layout.size > 0)) = true

instance (p b c d) : Decidable (Partition.Fits p b c d) := by
  unfold Partition.Fits
  infer_instance

private theorem selectKnown {b f h c s} (atSite : Holds b f h c s) (ids : List Nat)
    (known : ids ⊆ c.storage.initialized) :
    ∃ xs, Selects f.fields ids xs := by
  induction ids with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons i ids ih =>
    obtain ⟨x,atX,_⟩ := atSite.known.field (known List.mem_cons_self)
    obtain ⟨xs,len,all⟩ := ih (fun _ mem => known (List.mem_cons_of_mem _ mem))
    refine ⟨x :: xs,by simp [len],?_⟩
    rintro (_|j) k val
    · cases val; exact atX
    · exact all j _ val

/-- Resolve physical ownership only for disjoint initialized cells.
A zero-width projection supplies no exclusive byte claim. -/
def AvailableAt (b : Body) (c : Control) (ids : List Nat) : Prop :=
  ids.Nodup ∧ ∀ i ∈ ids, i ∈ c.storage.initialized ∧
    (b.fields[i]?.any (fun t => t.layout.size > 0)) = true

instance (b c ids) : Decidable (AvailableAt b c ids) := by
  unfold AvailableAt
  infer_instance

theorem project {b c f h s F ids} (ready : Holds b f h c s) (external : External F f.fields)
    (plan : AvailableAt b c ids) :
    ∃ xs, Selects f.fields ids xs ∧ Exposable F h (.fields xs (ids.map s.get)) := by
  have known : ids ⊆ c.storage.initialized := fun _ hi => (plan.2 _ hi).1
  obtain ⟨xs,sel⟩ := selectKnown ready ids known
  have positive : ∀ x ∈ xs, 0 < x.type.layout.size := by
    intro x hx
    obtain ⟨j,atX⟩ := List.mem_iff_getElem?.mp hx
    have bound := (List.getElem?_eq_some_iff.mp atX).choose
    rw [sel.1] at bound
    have eq := (sel.2 _ _ (List.getElem?_eq_getElem bound)).trans atX
    have check := (plan.2 _ (List.getElem_mem bound)).2
    simpa [← ready.types,eq] using check
  have fields := fieldView (sel.ready ready.ready plan.1) (ready.known.select sel known)
    positive (F := F) (fun a ha => (external a ha).smaller sel.subset)
  exact ⟨xs,sel,fields⟩

/-- Recover the selected assertions from physical loads and carry them
outside the provider's execution token until its audited return. -/
theorem Partition.frame {scope : Scope} {p : Partition} {b f h c s d} {lent : Fields} {F : Footprint}
    {cfg gs post} (plan : p.Fits b c d) (ready : Holds b f h c s)
    (external : Framed F h f) (loans : chooseFields f.fields d.loans = some lent)
    (invoke : ∀ G, Intact G h → External G lent → Triple G ⟨cfg,h⟩ gs post scope) :
    Triple F ⟨cfg,h⟩ gs post scope := by
  have valid : AvailableAt b c p.kept := ⟨plan.2.1,fun i hi => (plan.2.2 i hi).2⟩
  obtain ⟨xs,sel,fields⟩ := project ready external.free valid
  refine Triple.frame fields (invoke _ (fields.intact external.intact) ?_)
  intro a ha
  rcases ha with hf | mem
  · exact (external.free a hf).smaller (choose_iff.mp loans).subset
  · obtain ⟨x,hx,v,e⟩ := cells mem
    cases e
    obtain ⟨j,atX⟩ := List.mem_iff_getElem?.mp hx
    have bound := (List.getElem?_eq_some_iff.mp atX).choose
    rw [sel.1] at bound
    have eq := (sel.2 _ _ (List.getElem?_eq_getElem bound)).trans atX
    have free := (plan.2.2 _ (List.getElem_mem bound)).1
    rw [plan.1] at free
    exact (choose_iff.mp loans).other ready.ready eq free

end Svr.Logic.Spatial
