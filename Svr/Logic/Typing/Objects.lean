import Svr.Logic.Memory.Fields

/-! A Rust object may contain holes and fields in any memory order.
Allocation supplies a fresh provenance for all of its leaves. -/
namespace Svr.Logic.Memory
open Svr.Semantics Svr.Rust

private def fitsLeaf (ty : RustType) (f : RustType.Leaf) : Prop :=
  f.type.Representable ∧ f.offset + f.type.layout.size ≤ ty.layout.size ∧
    f.type.layout.physical.align ∣ f.offset ∧
    f.type.layout.physical.align ∣ ty.layout.physical.align

private def separated (a b : RustType.Leaf) : Prop :=
  a.offset + a.type.layout.size ≤ b.offset ∨ b.offset + b.type.layout.size ≤ a.offset

def Native (ty : RustType) : Prop :=
  ty.valid = true ∧ ty.layout.physical.wellFormed = true ∧
    (∀ f ∈ ty.leaves, fitsLeaf ty f) ∧ ty.leaves.Pairwise separated

instance (ty : RustType) : Decidable (Native ty) := by
  unfold Native fitsLeaf separated
  infer_instance

variable {h t u : Radium.Heap} {p : Radium.Loc} {ty : RustType} {xs : Fields}

theorem aligned_shift {l : Radium.Layout} (base : p.aligned l)
    {i : Nat} {d : Radium.Layout} (offset : d.align ∣ i) (align : d.align ∣ l.align) :
    (p.shift i).aligned d := by
  have baseAligned : (l.align : Int) ∣ p.addr := Int.dvd_of_emod_eq_zero
    (by simpa [Radium.Loc.aligned] using base)
  have off : (d.align : Int) ∣ (i : Int) := by exact_mod_cast offset
  have al : (d.align : Int) ∣ (l.align : Int) := by exact_mod_cast align
  have div := Int.dvd_add (Int.dvd_trans al baseAligned) off
  simpa [Radium.Loc.aligned,Radium.Loc.shift] using Int.emod_eq_zero_of_dvd div

private theorem subregion {l : Radium.Layout} {v : Radium.Value} (own : At h ⟨p,l⟩ v)
    (i : Nat) (d : Radium.Layout) (bound : i + d.size ≤ l.size)
    (offset : d.align ∣ i) (align : d.align ∣ l.align) :
    ∃ w, At h ⟨p.shift i,d⟩ w := by
  obtain ⟨id,base,k,pre,post,tag,pos,block⟩ := own.backing
  have hv : v.length = l.size := own.size
  have aligned := aligned_shift own.aligned offset align
  let w := (v.drop i).take d.size
  have sz : w.length = d.size := by simp [w]; omega
  have eq : v.take i ++ w ++ v.drop (i + d.size) = v := by
    rw [show v.take i ++ w = v.take (i+d.size) from List.take_add.symm,List.take_append_drop]
  refine ⟨w,aligned,sz,id,base,k,pre ++ v.take i,v.drop (i+d.size) ++ post,tag,?_,?_⟩
  · change p.addr = base + pre.length at pos
    simp only [Radium.Loc.shift,List.length_append,List.length_take]
    omega
  · have same : (pre ++ v.take i) ++ w ++ (v.drop (i+d.size) ++ post) = pre ++ v ++ post := by
      simpa only [List.append_assoc] using congrArg (fun z => pre ++ z ++ post) eq
    rw [same]
    exact block

theorem fields_ready {v : Radium.Value} (n : Native ty) (own : At h ⟨p,ty.layout.physical⟩ v) :
    Ready h (locateFields p ty) := by
  constructor
  · intro x mem
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
    obtain ⟨repr,bound,off,align⟩ := n.2.2.1 f hf
    exact ⟨repr, subregion own f.offset f.type.layout.physical bound off align⟩
  · refine List.pairwise_map.mpr (n.2.2.2.imp ?_)
    intro a b d
    simp only [separated] at d
    simp only [Apart, Field.region, Radium.Region.Apart, Radium.Loc.shift, Layout.physical]
    omega

/-- A group of projections has one base pointer with the required
extent and alignment. The byte contents are described separately by Ready. -/
structure Base (p : Radium.Loc) (ty : RustType) : Prop where
  allocated : ∃ id, p.provenance = .alloc id
  positive : 0 < p.addr
  limit : p.addr + ty.layout.size < Radium.IntType.usize.max
  aligned : p.aligned ty.layout.physical

inductive Placed : List RustType → Fields → Prop where
  | nil : Placed [] []
  | cons {p ty os xs} : Base p ty → Placed os xs →
      Placed (ty :: os) (locateFields p ty ++ xs)

theorem Placed.append {os ts : List RustType} {ys : Fields} (left : Placed os xs)
    (right : Placed ts ys) : Placed (os ++ ts) (xs ++ ys) := by
  induction left with
  | nil => exact right
  | cons base _ ih => rw [List.cons_append,List.append_assoc]; exact .cons base ih

/-- Regions in a stack frame point only to new allocations. -/
def Above (old : Nat) (xs : Fields) : Prop :=
  ∀ x ∈ xs, ∃ id ≥ old, x.loc.provenance = .alloc id

theorem Above.disjoint (high : Above h.blocks.length xs) {ys : Fields} (a : Ready h ys) :
    Disjoint xs ys := by
  intro x hx y hy
  obtain ⟨i,ge,tag⟩ := high x hx
  obtain ⟨_,_,own⟩ := a.valid y hy
  obtain ⟨j,lt,old⟩ := own.bound
  refine .inl ?_
  change x.loc.provenance ≠ _
  rw [tag,old]
  simp; omega

structure Reserved (h t : Radium.Heap) (os : List RustType) (xs : Fields) : Prop where
  types : xs.map Field.type = objectTypes os
  ready : Ready t xs
  above : Above h.blocks.length xs
  keeps : Keeps h t []
  spent : t.high ≤ h.high + objectCost os
  count : t.blocks.length = h.blocks.length + os.length
  grew : h.blocks.length ≤ t.blocks.length
  restore : (t.close h.blocks.length).active = h.active
  placed : Placed os xs

theorem reserve {os : List RustType} (valid : ∀ ty ∈ os, Native ty)
    (space : Room h (objectCost os)) :
    ∃ xs t, reserveObjects h os = some (xs,t) ∧ Reserved h t os xs := by
  induction os generalizing h with
  | nil =>
    refine ⟨[],h,rfl,⟨rfl,Ready.nil _,by simp [Above],Keeps.refl _ _,Nat.le_refl _,rfl,Nat.le_refl _,?_,.nil⟩⟩
    funext i
    by_cases lt : i < h.blocks.length
    · unfold Radium.Heap.active
      rw [Radium.Heap.close_old lt]
    · rw [Radium.Heap.active_close]
      simp [Radium.Heap.active, List.getElem?_eq_none (Nat.le_of_not_gt lt)]
  | cons ty os ih =>
    have nat := valid ty (by simp)
    obtain ⟨p,t,alloc,fresh⟩ := allocate (k := .stack)
      (space.mono (by rw [objectCost]; exact Nat.le_add_right ..)) nat.2.1
      (v := List.replicate ty.layout.size .poison) (by simp [Layout.physical]) (by simp)
    have root := fields_ready nat fresh.owned
    have remaining : Room t (objectCost os) := by
      unfold Room at *
      rw [objectCost] at space
      have := fresh.room
      omega
    obtain ⟨ys,u,rest,ok⟩ := ih (fun x m => valid x (by simp [m])) remaining
    have head := Keeps.ready (ys := locateFields p ty) ok.keeps (by simp [Disjoint]) root
    have sep := ok.above.disjoint root
    have keep : Keeps h t [] := fun a _ => fresh.frame a
    refine ⟨locateFields p ty ++ ys, u,?_, ⟨?_, ready_append.mpr ⟨head,ok.ready,sep.symm⟩,
      ?_, keep.trans ok.keeps, ?_, ?_, ?_, ?_,?_⟩⟩
    · simp [reserveObjects,Radium.Heap.reserve,Layout.physical] at alloc ⊢
      simp [alloc,rest]
    · simp [ok.types,objectTypes,locateFields,RustType.scalars,Function.comp_def]
    · intro x hx
      rcases List.mem_append.mp hx with he | he
      · obtain ⟨f,_,rfl⟩ := List.mem_map.mp he
        exact ⟨_,Nat.le_refl _,fresh.id⟩
      · obtain ⟨j,ge,hj⟩ := ok.above x he
        exact ⟨j,by rw [fresh.length] at ge; omega,hj⟩
    · rw [objectCost]
      have := ok.spent
      have := fresh.room
      omega
    · rw [ok.count,fresh.length,List.length_cons]; omega
    · have := ok.grew
      rw [fresh.length] at this
      omega
    · have le : h.blocks.length ≤ t.blocks.length := by rw [fresh.length]; omega
      rw [← Radium.Heap.close_nested u le,Radium.Heap.close_congr ok.restore,fresh.restore rfl]
    · exact .cons ⟨⟨_,fresh.id⟩,fresh.positive,fresh.limit,fresh.owned.aligned⟩ ok.placed

end Svr.Logic.Memory
