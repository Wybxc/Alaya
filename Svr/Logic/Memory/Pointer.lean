import Svr.Logic.Memory.PointsTo
import Svr.Semantics.Place

/-! A pointer cell and the object it names can be owned separately.
Loading resolves the stored provenance. Storing preserves every
disjoint region, including the pointee and neighbouring fields. -/
namespace Svr.Logic.Memory
open Svr.Semantics Radium

variable {x y : Address} {kind : Svr.Rust.PointerKind} {h : Heap} {v w : Value}

def Encodable (y : Address) : Prop :=
  0 < y.loc.addr ∧ IntType.usize.contains y.loc.addr

theorem At.deref (slot : At h x.region (pointerBytes y.loc))
    (target : At h y.region w) (ty : x.type = .pointer ⟨8,8⟩ kind y.type)
    (ok : Encodable y) : x.deref h = some y := by
  have enc : encodePtr y.loc = some (pointerBytes y.loc) := by simp [encodePtr,ok.2]
  obtain ⟨id,_,tag⟩ := target.bound
  have dec := Address.decode (t := y.type) enc id tag ok.1 target.aligned
  have live : h.alive y.loc ∧ h.inBounds y.loc y.type.layout.size := target.live
  simp [Address.deref,ty,guard,slot.read,dec,live.1,live.2]

theorem At.storePointer (slot : At h x.region v) (target : At h y.region w)
    (sep : x.region.Apart y.region) (ty : x.type = .pointer ⟨8,8⟩ kind y.type)
    (ok : Encodable y) :
    ∃ t, x.storePointer h y = some t ∧ At t x.region (pointerBytes y.loc) ∧
      x.deref t = some y ∧ Preserves h t x.region ∧ Shape t = Shape h := by
  have size : (pointerBytes y.loc).length = x.region.layout.size := by
    rw [Address.region,ty]
    rfl
  obtain ⟨t,store,after,kept,same⟩ := slot.write size
  refine ⟨t,?_,after,after.deref (kept sep target) ty ok,kept,same⟩
  have live : h.alive y.loc ∧ h.inBounds y.loc y.type.layout.size := target.live
  have aligned : y.loc.aligned y.type.layout.physical := target.aligned
  cases kind <;> simp [Address.storePointer,ty,guard,Address.pointer,encodePtr,
    ok.1,ok.2,aligned,live.1,live.2,store]

open Noel Ghost
open scoped Noel.Logic

theorem pointsTo_deref {σ : Signature} [InG σ HeapRole Piece]
    (h : Heap) (w : Value) (ty : x.type = .pointer ⟨8,8⟩ kind y.type) (ok : Encodable y) :
    interp σ h ∗ₙ (pointsTo σ x.region (pointerBytes y.loc) ∗ₙ pointsTo σ y.region w) ⊢ₙ
      Connectives.pure (x.deref h = some y) := by
  rw [pointsTo,pointsTo,asset,asset,owns_join]
  refine Complete.trans (lookup h _) (BI.pure_mono fun valid => ?_)
  obtain ⟨slot,target,_⟩ := Piece.valid_join.mp valid
  obtain ⟨_,a,rfl⟩ := Piece.valid_single.mp slot
  obtain ⟨_,b,rfl⟩ := Piece.valid_single.mp target
  exact a.deref b ty ok

end Svr.Logic.Memory
