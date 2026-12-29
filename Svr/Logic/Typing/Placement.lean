import Svr.Logic.Typing.Objects
import Svr.Logic.Memory.Selection

/-! Relate declaration indices to actual Rust subobjects. A single pointer
must account for the entire borrowed type, including the relative offsets
of its fields. A call may lend disjoint subobjects in any argument order. -/
namespace Svr.Logic.Memory
open Svr.Semantics Svr.Rust

private def offset (root : RustType) (i : Nat) (ty : RustType) :=
  (root.leaves[i]?.map RustType.Leaf.offset).getD 0 -
    (ty.leaves.head?.map RustType.Leaf.offset).getD 0

def Embedded (root : RustType) (i : Nat) (ty : RustType) : Prop :=
  let n := offset root i ty
  0 < ty.leaves.length ∧ i + ty.leaves.length ≤ root.leaves.length ∧
    n + ty.layout.size ≤ root.layout.size ∧
    ty.layout.physical.align ∣ n ∧ ty.layout.physical.align ∣ root.layout.physical.align ∧
    (root.leaves.drop i).take ty.leaves.length =
      ty.leaves.map (fun x => {x with offset := n + x.offset})

instance (root i ty) : Decidable (Embedded root i ty) := by unfold Embedded; dsimp; infer_instance

def projects : List RustType → Nat → RustType → Bool
  | [], _, _ => false
  | root :: rest, i, ty =>
    if i < root.leaves.length then decide (Embedded root i ty)
    else projects rest (i-root.leaves.length) ty

variable {os ts : List RustType} {ty : RustType} {xs ys : Fields} {i : Nat}

theorem Placed.project (placed : Placed os xs) (valid : projects os i ty) :
    0 < ty.leaves.length ∧ i + ty.leaves.length ≤ xs.length ∧
    ∃ p, Base p ty ∧ (xs.drop i).take ty.leaves.length = locateFields p ty := by
  induction placed generalizing i with
  | nil => contradiction
  | @cons p root rest tail base _ ih =>
    have count : (locateFields p root).length = root.leaves.length := by simp [locateFields]
    rw [projects] at valid
    split at valid
    · rename_i inside
      let n := offset root i ty
      obtain ⟨pos,bound,extent,align,divides,shape⟩ := of_decide_eq_true valid
      refine ⟨pos,by rw [List.length_append,count]; omega,p.shift n,?_,?_⟩
      · refine ⟨base.allocated,?_,?_,aligned_shift base.aligned align divides⟩
        · have := base.positive; simp only [Radium.Loc.shift]; omega
        · have := base.limit
          change n + ty.layout.size ≤ root.layout.size at extent
          simp only [Radium.Loc.shift]
          omega
      · rw [List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by rw [List.length_drop]; omega)]
        unfold locateFields
        rw [← List.map_drop,← List.map_take,shape,List.map_map]
        apply List.map_inj_left.mpr
        intro leaf _
        simp [Radium.Loc.shift,n,Int.add_assoc]
    · rename_i outside
      obtain ⟨pos,bound,p,base,equal⟩ := ih valid
      refine ⟨pos,by rw [List.length_append,count]; omega,p,base,?_⟩
      rw [List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,count]
      exact equal

/-- One contiguous group per mutable parameter, in parameter order. -/
def lends (os : List RustType) : List Nat → List RustType → Bool
  | ids, [] => ids.isEmpty
  | [], _ :: _ => false
  | i :: is, t :: ts =>
    let ids := i :: is
    projects os i t && ids.take t.leaves.length == List.range' i t.leaves.length &&
      lends os (ids.drop t.leaves.length) ts

theorem Placed.lend {ids : List Nat} (placed : Placed os xs) (ok : lends os ids ts)
    (chosen : chooseFields xs ids = some ys) : Placed ts ys := by
  induction ts generalizing ids ys with
  | nil =>
    cases ids <;> simp [lends] at ok
    cases chosen
    exact .nil
  | cons ty ts ih =>
    cases ids with
    | nil => contradiction
    | cons i is =>
      simp only [lends,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨⟨fit,head⟩,tail⟩ := ok
      obtain ⟨_,bound,p,base,eq⟩ := placed.project fit
      have group := choose_iff.mpr (slice xs i ty.leaves.length bound)
      rw [eq] at group
      unfold chooseFields at chosen group
      rw [← List.take_append_drop ty.leaves.length (i :: is),head,List.mapM_append,group] at chosen
      obtain ⟨_,hhead,after⟩ := Option.bind_eq_some_iff.mp chosen
      cases hhead
      obtain ⟨rest,sel,e⟩ := Option.bind_eq_some_iff.mp after
      cases e
      exact .cons base (ih tail sel)

def frameObjects (b : Body) := b.cfg.signature.owners ++ b.cfg.objects

def RegisterFits (b : Body) (r : Binding) : Prop :=
  match r.pointee b with
  | none => False
  | some t => r.width = t.leaves.length ∧ projects (frameObjects b) r.base t = true

instance (b r) : Decidable (RegisterFits b r) := by unfold RegisterFits; split <;> infer_instance

def PointsInto (b : Body) (f : Frame) (r : Binding) : Prop :=
  ∃ t p, r.pointee b = some t ∧ Base p t ∧
    f.pointer b r = some (Radium.pointerBytes p) ∧
    r.deref b (Radium.pointerBytes p) = some ⟨p,t⟩ ∧
    (f.fields.drop r.base).take r.width = locateFields p t

theorem Placed.pointer {f : Frame} {b : Body} {r : Binding}
    (placed : Placed (frameObjects b) f.fields) (ok : RegisterFits b r) :
    PointsInto b f r := by
  unfold RegisterFits at ok
  cases tag : r.pointee b with
  | none => simp [tag] at ok
  | some t =>
    rw [tag] at ok
    obtain ⟨len,view⟩ := ok
    obtain ⟨pos,_,p,base,equal⟩ := placed.project view
    have fits : Radium.IntType.usize.contains p.addr := by
      have := base.positive
      have := base.limit
      have lower : Radium.IntType.usize.min = 0 := rfl
      simp only [Radium.IntType.contains,lower,Bool.and_eq_true,decide_eq_true_eq]
      omega
    have enc : Radium.encodePtr p = some (Radium.pointerBytes p) := by simp [Radium.encodePtr,fits]
    refine ⟨t,p,tag,base,?_,?_,by rw [len,equal]⟩
    · have first := congrArg (fun xs => xs[0]?) equal
      simp only [List.getElem?_take_of_lt pos,List.getElem?_drop,Nat.add_zero,locateFields,
        List.getElem?_map] at first
      let leaf := t.leaves[0]
      have atLeaf : t.leaves[0]? = some leaf := List.getElem?_eq_getElem pos
      have cancel : (p.shift leaf.offset).shift (-(leaf.offset : Int)) = p := by
        simp [Radium.Loc.shift, show p.addr + leaf.offset + -(leaf.offset : Int) = p.addr by omega]
      simp [Frame.pointer,first,tag,List.head?_eq_getElem?,atLeaf,cancel,enc,equal,guard]
    · obtain ⟨id,provenance⟩ := base.allocated
      simp [Binding.deref,tag,len,guard,Address.decode enc id provenance base.positive base.aligned]

theorem PointsInto.live {f : Frame} {b : Body} {r : Binding} {h : Radium.Heap}
    (live : Ready h f.fields) (points : PointsInto b f r) :
    ∃ a, r.deref b ((f.pointer b r).getD []) = some a ∧ h.alive a.loc ∧
      (f.fields.drop r.base).take r.width = a.fields := by
  obtain ⟨t,p,tag,base,enc,dec,layout⟩ := points
  refine ⟨⟨p,t⟩,by simp [enc,dec],?_,layout⟩
  have nonempty : t.leaves ≠ [] := by
    intro he
    simp [Frame.pointer,tag,he] at enc
  obtain ⟨leaf,rest,head⟩ := List.exists_cons_of_ne_nil nonempty
  have mem : Field.mk (p.shift leaf.offset) leaf.type ∈ f.fields := by
    apply List.mem_of_mem_drop (i := r.base)
    apply List.mem_of_mem_take (i := r.width)
    rw [layout]
    simp [locateFields,head]
  obtain ⟨_,v,atX⟩ := live.valid _ mem
  obtain ⟨id,addr,k,pre,post,prov,_,block⟩ := atX.backing
  change p.provenance = .alloc id at prov
  change h.alive p = true
  unfold Block at block
  simp [Radium.Heap.alive,prov,block,record]

theorem Placed.checkPointers {f : Frame} {b : Body} {c : Control} {h : Radium.Heap}
    (placed : Placed (frameObjects b) f.fields) (live : Ready h f.fields)
    (ok : ∀ r ∈ c.registers, RegisterFits b r) (es : Events) :
    f.addresses b h es c.registers (f.pointers b c) = some f.fields := by
  unfold Frame.pointers
  generalize c.registers = regs at *
  induction regs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨a,dec,alive,layout⟩ := (placed.pointer (ok r (by simp))).live live
    have tail := ih (fun y hy => ok y (by simp [hy]))
    simp [Frame.addresses,dec,alive,tail,guard,← layout,← List.drop_drop]

private theorem forward_eq (f : Frame) (b : Body) (r : Binding) (rs : Refs) :
    forward b r ((f.pointer b r).getD []) rs
      (rs.map fun old => (old.holder,(f.pointer b old).getD [])) = (f.pointer b r).getD [] := by
  induction rs with
  | nil => rfl
  | cons old rs ih =>
    simp only [List.map_cons,forward]
    split
    · rename_i eq
      simp only [Bool.and_eq_true,beq_iff_eq] at eq
      rw [Frame.pointer,Frame.pointer,eq.1.2,eq.2]
    · exact ih

theorem carry_eq (f : Frame) (b : Body) (c : Control) :
    f.carry b c.registers (f.pointers b c) = f.pointers b := by
  funext t
  simp only [Frame.carry,Frame.pointers,forward_eq]

end Svr.Logic.Memory
