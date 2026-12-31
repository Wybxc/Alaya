import Svr.Logic.Program.Allocation
import Alaya.Language.Audit

/-! Indexed loads and stores using ownership of an entire allocation.
The machine instruction and its checked index are shared with single-cell
access. The spatial continuation receives the updated initialized prefix. -/
namespace Svr.Logic.Spatial
open Svr.Semantics Svr.Rust Svr.Spec Memory Noel Ghost Jingle.Std LifetimeLogic
open scoped Noel.Logic

def retainedPrefix (keep : Bool) (before : List Int) (v : Int) (tail : List Int) :=
  if keep then before ++ v :: tail else before

def freshAddress (key : Int) :=
  ((ScalarType.address false).lo ≤ key ∧ key ≤ (ScalarType.address false).hi) ∧
  0 < key % Radium.Handle.radix

private theorem freshAddress_of (addr : HeapAddress) : freshAddress addr.key := by
  have eq := congrArg Radium.Loc.addr addr.location
  rw [Radium.Handle.location,ite_eq_right addr.nonzero] at eq
  change addr.key % Radium.Handle.radix = addr.base at eq
  exact ⟨addr.fits false,eq.symm ▸ addr.positive⟩

def freshBuffer {A : Type} (b : BI A) (cell : Cells A) (ty : ScalarType) (n key : Int) :=
  Alaya.BI.sep b (Alaya.BI.emptyFact b (freshAddress key))
    (cell (.array ty []) key n)

/-- A proof can choose a smaller reservation than the largest array
allowed by `Layout::array`. Each allocation proves that its actual byte
length fits. No bound is assumed by the operational semantics. -/
def bufferLimit (ty : ScalarType) (count : Nat) :=
  min (2^63 - 1) (count * ty.layout.size)

def bufferCost (ty : ScalarType) (count : Nat) :=
  bufferLimit ty count + ty.layout.physical.align

private theorem addressSlot {addr : HeapAddress} {x : HeapSlot} {ty : ScalarType} {n : Int}
    (loc : addr.loc = x.loc) (layout : x.layout = ty.layout.physical.array n.toNat) :
    Buffer.atKey ty addr.key n = x := by
  have eq := addr.location.trans loc
  rw [Radium.Handle.location,ite_eq_right addr.nonzero] at eq
  cases x
  simp only [HeapSlot.loc,Radium.Loc.mk.injEq,Radium.Provenance.alloc.injEq] at eq
  exact HeapSlot.mk.injEq .. |>.mpr ⟨eq.1,eq.2,layout.symm⟩

/-- Access from a base and an index, or through an already offset pointer.
The latter still requires the allocation at its original base. -/
def AtIndex (ty : ScalarType) (base ptr index : Int) (i : Nat) : Prop :=
  (ptr = base ∧ index = i) ∨
  (index = 0 ∧ ptr = base + (i : Int) * ty.layout.size)

theorem AtIndex.project {ty : ScalarType} {base ptr index cap : Int} {i : Nat}
    (offset : AtIndex ty base ptr index i) (layout : Buffer.Valid ty base cap)
    (le : i ≤ cap.toNat) (roots : Fields) :
    CellPath.project roots index (.buffer ptr ty) =
      some (Buffer.slot (Buffer.atKey ty base cap) ty i) := by
  rcases offset with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [CellPath.project,layout.location]; rfl
  · rw [CellPath.project,(layout.address le).1]
    simp [elementAt,Radium.Loc.offset,Radium.Loc.shift,Buffer.slot]

namespace Executes

variable [Model] {loans : Schedule} {i : Image} {c : Control} {ps qs : Permissions}
  {s : Values} {P : SpatialProp} {K : Values → SpatialProp} {bases : Fields}
  {es : Events} {e : Edge} {scope : Scope} {fee : HeapEffect}
  {key capacity : Int} {before tail : List Int}

/-- Forming a reference requires a live, initialized element even if the
reference will never be dereferenced. Keep the allocation intact and return
the observed address of this slot to the continuation. -/
theorem formIndex {dst : Nat} {ty : ScalarType} {base index : Scalar} {xs : List Int}
    (p : TypedStatement loans i c ps (.formIndex dst ty base index e) es qs)
    (valid : 0 ≤ index.eval s ∧ index.eval s < Int.ofNat (2^63 / ty.layout.size))
    (inside : index.eval s < (xs.length : Int))
    (next : let addr := base.eval s + index.eval s * ty.layout.size
            (ScalarType.address false).lo ≤ addr ∧ addr ≤ (ScalarType.address false).hi →
              Continues loans i qs e bases
                (patch i.body.fields.length s (List.range' dst 1) [addr]) P K scope fee) :
    let addr := base.eval s + index.eval s * ty.layout.size
    Executes loans i c ps bases s
      (cells bases (.array ty xs) (base.eval s) capacity ∗ₙ
        (cells bases (.array ty xs) (base.eval s) capacity -∗ₙ
          (Connectives.pure ((ScalarType.address false).lo ≤ addr ∧
            addr ≤ (ScalarType.address false).hi) →ₙ P))) K scope fee := by
  intro addr f h k gs hold roots types room limit saved protectedFields extra start stack E Φ stage ok kont
  obtain ⟨fromPtr,fromIndex,write,init⟩ := p.checked
  let x := Buffer.atKey ty (base.eval s) capacity
  simp only [cells,CellPath.project,BI.sep_assoc.to_eq]
  rw [HeapStep.group]
  refine BI.pure_elim _ (Complete.trans Jingle.BI.sep_elim_left
    (Complete.trans Jingle.BI.sep_elim_left (HeapStep.inspect limit h x _))) ?_
  intro owned
  obtain ⟨bytes,live,layout,contents⟩ := owned.1
  have small : (index.eval s).toNat < xs.length := by omega
  have le := Nat.le_trans (Nat.le_of_lt small) (contents.bound layout.layout live)
  have read := Buffer.readAt layout.layout live contents small
  have bound := (layout.address le).2
  have obs := layout.observe le
  rw [Int.toNat_of_nonneg valid.1] at bound obs
  have readPtr := hold.known.eval (e := base) (fun j hj => fromPtr j hj)
  have readIndex := hold.known.eval (e := index) (fun j hj => fromIndex j hj)
  have accept : Buffer.payload ty (base.eval s) capacity xs bytes := ⟨layout,contents⟩
  have fit : fits (ofFields [addr]) 0 [.address false] := ⟨bound.1,bound.2,trivial⟩
  obtain ⟨t,store,ready,kept,shape⟩ := hold.store write ⟨[addr],rfl,fit⟩ init
  change storeFields h ((f.fields.drop dst).take 1) [addr] = some t at store
  obtain ⟨_,more,go⟩ := next bound
  have step : Step ⟨running i c f k,h⟩ (es ++ e.events) ⟨running i e.target f k,t⟩ := by
    apply p.actual hold
    simp only [Buffer.slot, Int.toNat_of_nonneg valid.1] at read obs
    simp only [Semantics.advance,readPtr,readIndex,guard,Option.bind_eq_bind,Option.bind_some]
    rw [ite_eq_left valid]
    simp [layout.location,read,obs,
      addr,store,running,follow]
  have auth := Authorized.localStep (i := i) (gs := gs) (k := k)
    (t := t) (d := e.target) (p.permit more hold)
  have frozen := PreservesFields.of_keeps kept protectedFields.apart
  refine authorizedStep step auth HeapStep.pinned
    (HeapStep.observe owned live accept protectedFields kept (shape_active shape)) _ ?_
  intro child earlier
  rw [← HeapStep.group]
  refine Complete.trans (BI.sep_mono_right (Complete.trans BI.sep_assoc.mpr
    (BI.sep_mono_left (Complete.trans BI.wand_elim_right (BI.pure_imp_elim bound)))))
    (go f t k gs ready roots types (room.change shape) limit saved
      (protectedFields.advance frozen) extra E Φ child ⟨stage,ok,earlier⟩ ?_)
  intro r u trace active keeps bounded retained ptr
  exact Complete.trans (kont r u (.cons step auth trace) (Completed.before active shape)
    (frozen.trans keeps) bounded retained ptr) (Stage.down earlier)

theorem loadBuffer {addr : Int} {dst : Nat} {src : Index} {v : Int} {keep : Bool}
    (p : TypedStatement loans i c ps (.loadIndex dst src e) es qs)
    (valid : 0 ≤ src.index.eval s ∧ src.index.eval s < src.length.eval s)
    (path : src.path s = .buffer addr src.element)
    (offset : AtIndex src.element key addr (src.index.eval s) before.length)
    (next : src.element.lo ≤ v ∧ v ≤ src.element.hi → Continues loans i qs e bases
      (patch i.body.fields.length s (List.range' dst 1) [v]) P K scope fee) :
    Executes loans i c ps bases s
      (cells bases (.array src.element (before ++ v :: tail)) key capacity ∗ₙ
        (cells bases (.array src.element (retainedPrefix keep before v tail)) key capacity -∗ₙ
          (Connectives.pure (src.element.lo ≤ v ∧ v ≤ src.element.hi) →ₙ P))) K scope fee := by
  intro f h k gs hold roots types room limit saved protectedFields extra start stack E Φ stage ok kont
  obtain ⟨used,_,write,init⟩ := p.checked
  let x := Buffer.atKey src.element key capacity
  simp only [cells,CellPath.project,BI.sep_assoc.to_eq]
  rw [HeapStep.group]
  refine BI.pure_elim _ (Complete.trans Jingle.BI.sep_elim_left
    (Complete.trans Jingle.BI.sep_elim_left (HeapStep.inspect limit h x _))) ?_
  intro owned
  obtain ⟨bytes,live,layout,contents⟩ := owned.1
  have le : before.length ≤ capacity.toNat := by
    have h := contents.bound layout.layout live
    simp only [List.length_append,List.length_cons] at h
    omega
  have loc := Indexed.resolve (x := Buffer.slot x src.element before.length)
    (src := src) hold used (by rw [path]; exact offset.project layout le _) rfl valid
  obtain ⟨read,bound⟩ := Buffer.read layout.layout live contents
  have accept : Buffer.payload src.element key capacity (retainedPrefix keep before v tail) bytes := by
    refine ⟨layout,?_⟩
    cases keep
    · exact contents.forget
    · exact contents
  have fit : fits (ofFields [v]) 0 [src.element] := ⟨bound.1,bound.2,trivial⟩
  obtain ⟨t,store,ready,kept,shape⟩ := hold.store write ⟨[v],rfl,fit⟩ init
  change storeFields h ((f.fields.drop dst).take 1) [v] = some t at store
  obtain ⟨_,more,go⟩ := next bound
  have step : Step ⟨running i c f k,h⟩ (es ++ e.events) ⟨running i e.target f k,t⟩ :=
    p.actual hold (by simp [Semantics.advance,x,loc,read,store,running,follow])
  have auth := Authorized.localStep (i := i) (gs := gs) (k := k)
    (t := t) (d := e.target) (p.permit more hold)
  have frozen := PreservesFields.of_keeps kept protectedFields.apart
  refine authorizedStep step auth HeapStep.pinned
    (HeapStep.observe owned live accept protectedFields kept (shape_active shape)) _ ?_
  intro child earlier
  rw [← HeapStep.group]
  refine Complete.trans (BI.sep_mono_right (Complete.trans BI.sep_assoc.mpr
    (BI.sep_mono_left (Complete.trans BI.wand_elim_right (BI.pure_imp_elim bound)))))
    (go f t k gs ready roots types (room.change shape) limit saved
      (protectedFields.advance frozen) extra E Φ child ⟨stage,ok,earlier⟩ ?_)
  intro r u trace active keeps bounded retained ptr
  exact Complete.trans (kont r u (.cons step auth trace) (Completed.before active shape)
    (frozen.trans keeps) bounded retained ptr) (Stage.down earlier)

theorem storeBuffer {addr : Int} {dst : Index} {value : Scalar}
    (p : TypedStatement loans i c ps (.storeIndex dst value e) es qs)
    (valid : 0 ≤ dst.index.eval s ∧ dst.index.eval s < dst.length.eval s)
    (path : dst.path s = .buffer addr dst.element)
    (offset : AtIndex dst.element key addr (dst.index.eval s) before.length)
    (space : (before.length : Int) < capacity)
    (fits : dst.element.lo ≤ value.eval s ∧ value.eval s ≤ dst.element.hi)
    (after : Continues loans i qs e bases s P K scope fee) :
    Executes loans i c ps bases s
      (cells bases (.array dst.element (before ++ tail)) key capacity ∗ₙ
        (cells bases (.array dst.element (before ++ value.eval s :: tail.tail)) key capacity -∗ₙ P))
      K scope fee := by
  intro f h k gs hold roots types room limit saved protectedFields extra start stack E Φ stage ok kont
  obtain ⟨used,_,source,same⟩ := p.checked
  let x := Buffer.atKey dst.element key capacity
  simp only [cells,CellPath.project,BI.sep_assoc.to_eq]
  rw [HeapStep.group]
  refine BI.pure_elim _ (Complete.trans Jingle.BI.sep_elim_left
    (Complete.trans Jingle.BI.sep_elim_left (HeapStep.inspect limit h x _))) ?_
  intro owned
  obtain ⟨bytes,live,layout,contents⟩ := owned.1
  have loc := Indexed.resolve (x := Buffer.slot x dst.element before.length)
    (src := dst) hold used (by rw [path]; exact offset.project layout (by omega) _) rfl valid
  have read := hold.known.eval (e := value) (fun j hj => source j hj)
  obtain ⟨t,w,written,fresh,stored,kept,shape⟩ :=
    Buffer.write layout.layout live contents (by omega) fits
  have accept : Buffer.payload dst.element key capacity (before ++ value.eval s :: tail.tail) w :=
    ⟨layout,stored⟩
  have protected' := owned.preserve kept
  have ready := (protected'.subset protectedFields.visible).restore (hold.same same)
  have frozen := protected'.subset protectedFields.saved
  obtain ⟨_,more,go⟩ := after
  have step : Step ⟨running i c f k,h⟩ (es ++ e.events) ⟨running i e.target f k,t⟩ :=
    p.actual hold (by simp [Semantics.advance,x,loc,read,written,running,follow])
  have auth := Authorized.localStep (i := i) (gs := gs) (k := k)
    (t := t) (d := e.target) (p.permit more hold)
  refine authorizedStep step auth HeapStep.pinned
    (HeapStep.update owned fresh accept kept (shape_active shape)) _ ?_
  intro child earlier
  rw [← HeapStep.group]
  refine Complete.trans (BI.sep_mono_right
    (Complete.trans BI.sep_assoc.mpr (BI.sep_mono_left BI.wand_elim_right)))
    (go f t k gs ready roots types (room.change shape) limit saved
      (protectedFields.advance frozen) extra E Φ child ⟨stage,ok,earlier⟩ ?_)
  intro r u trace active keeps bounded retained ptr
  exact Complete.trans (kont r u (.cons step auth trace) (Completed.before active shape)
    (frozen.trans keeps) bounded retained ptr) (Stage.down earlier)

theorem allocArray {dst cap : Nat} {count : Scalar} {ty : ScalarType} {next : Int → SpatialProp}
    (p : TypedStatement loans i c ps (.allocArray dst ty count e) es qs)
    (covered : 0 < count.eval s ∧ (count.eval s).toNat * ty.layout.size ≤ bufferLimit ty cap)
    (after : ∀ key, Continues loans i qs e bases
      (patch i.body.fields.length s (List.range' dst 1) [key]) (next key) K scope fee) :
    Executes loans i c ps bases s
      (Alaya.BI.saved inferInstance (freshBuffer inferInstance (cells bases) ty (count.eval s)) next)
      K scope (fee.spend (bufferCost ty cap)) := by
  have bound : 0 < count.eval s ∧ (count.eval s).toNat * ty.layout.size < 2^63 :=
    ⟨covered.1,Nat.lt_of_le_of_lt (Nat.le_trans covered.2 (Nat.min_le_left ..)) (by decide)⟩
  obtain ⟨used,write,init,native,aligned,pos,plain⟩ := p.checked
  let n := count.eval s
  let l := ty.layout.physical.array n.toNat
  have size : l.size = n.toNat * ty.layout.size := by rw [Nat.mul_comm]; rfl
  have valid : l.wellFormed := by
    have stride := Nat.dvd_of_mod_eq_zero (show ty.layout.physical.size % ty.layout.physical.align = 0
      by simpa [Radium.Layout.wellFormed] using aligned)
    simp only [Radium.Layout.wellFormed,beq_iff_eq]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans stride (Nat.dvd_mul_right ..))
  have positive : 0 < l.size := by rw [size]; exact Nat.mul_pos (by unfold n; omega) pos
  have cost : Radium.Heap.LayoutCost l ≤ bufferCost ty cap := by
    apply Nat.add_le_add_right
    rw [size]
    exact covered.2
  refine Executes.weaken (fee := fee.spend (Radium.Heap.LayoutCost l)) ?_
    (HeapEffect.spend_mono fee cost)
  refine createBlock p l (List.replicate l.size .poison) .rawAddress
    (fun key => Buffer.payload ty key n []) _ valid (List.length_replicate) positive write init
    (fun addr => addr.fits true) ?_ ?_ ?_ after
  · intro addr small
    have eq := congrArg Radium.Loc.addr addr.location
    rw [Radium.Handle.location,ite_eq_right addr.nonzero] at eq
    change addr.key % Radium.Handle.radix = addr.base at eq
    rw [size] at small
    exact ⟨⟨(addr.fits false).1,(addr.fits false).2,(freshAddress_of addr).2,
      by rw [eq]; exact small,bound.1,bound.2,plain,rfl,native,aligned,pos⟩,Buffer.empty ..⟩
  · intro x addr loc layout
    have slot : Buffer.atKey ty addr.key n = x := addressSlot loc layout
    change Memory.owns resources _ ⊢ₙ
      Alaya.BI.emptyFact _ _ ∗ₙ Memory.owns resources
        ((Buffer.atKey ty addr.key n).piece (Buffer.payload ty addr.key n []))
    rw [slot]
    exact Complete.trans BI.emp_sep.mpr
      (BI.sep_mono_left (Alaya.BI.emptyIntro inferInstance _ (freshAddress_of addr)))
  · intro f h k ptr t u hold created store
    have read := hold.known.eval (e := count) (fun j hj => used j hj)
    change h.reserve .heap (ty.layout.physical.array (count.eval s).toNat) = some (ptr,t) at created
    exact p.actual hold (by simp [Semantics.advance,read,guard,bound,created,store,running,follow])

theorem freeArray {ptr count : Scalar} {ty : ScalarType} {contents : List Int}
    (p : TypedStatement loans i c ps (.freeArray ty ptr count e) es qs)
    (after : Continues loans i qs e bases s P K scope fee) :
    Executes loans i c ps bases s
      (cells bases (.array ty contents) (ptr.eval s) (count.eval s) ∗ₙ P) K scope (fee.spend 0) := by
  obtain ⟨used,same⟩ := p.checked
  refine freeBlock p (Buffer.atKey ty (ptr.eval s) (count.eval s))
    (Buffer.payload ty (ptr.eval s) (count.eval s) contents) same ?_ after
  intro f h k t v hold valid freed
  have read := hold.known.eval (e := ptr) (fun j hj => used j (List.mem_append_left _ hj))
  have len := hold.known.eval (e := count) (fun j hj => used j (List.mem_append_right _ hj))
  rw [← valid.1.location] at freed
  change h.free .heap (Radium.Handle.location (ptr.eval s))
    (ty.layout.physical.array (count.eval s).toNat) = some t at freed
  exact p.actual hold (by simp [Semantics.advance,read,len,freed,running,follow])

end Executes
run_meta Alaya.Language.audit [``Executes.loadBuffer, ``Executes.storeBuffer,
  ``Executes.allocArray, ``Executes.freeArray]
end Svr.Logic.Spatial
