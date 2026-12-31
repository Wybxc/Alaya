import Svr.Logic.Program.Assertion

/-! Common lifecycle of a dynamically allocated block. Payload-specific
rules supply a layout, initial bytes, a typed result and a continuation
for the fresh address. The allocation ticket, physical step, frame and
resource budget are accounted for once. -/
namespace Svr.Logic.Spatial.Executes
open Svr.Semantics Svr.Rust Svr.Spec Memory Noel Ghost Jingle.Std LifetimeLogic
open scoped Noel.Logic
variable [Model] {a : Action}
variable {loans : Schedule} {i : Image} {c : Control} {ps qs : Permissions}
  {s : Values} {P : SpatialProp} {K : Values → SpatialProp} {bases : Fields}
  {es : Events} {e : Edge} {scope : Scope} {fee : HeapEffect}

theorem createBlock {dst : Nat} {next : Int → SpatialProp} (p : TypedStatement loans i c ps a es qs)
    (l : Radium.Layout) (initial : Radium.Value) (result : ScalarType)
    (payload : Int → Radium.Value → Prop) (offer : Int → SpatialProp)
    (valid : l.wellFormed) (length : initial.length = l.size) (pos : 0 < l.size)
    (write : Writes i.body dst [result]) (init : InitializedAfter c dst 1 e)
    (bounds : ∀ addr : HeapAddress, result.lo ≤ addr.key ∧ addr.key ≤ result.hi)
    (accepts : ∀ addr : HeapAddress, addr.base + (l.size : Int) < Radium.Handle.radix →
      payload addr.key initial)
    (present : ∀ (x : HeapSlot) (addr : HeapAddress), addr.loc = x.loc → x.layout = l →
      Memory.owns resources (x.piece (payload addr.key)) ⊢ₙ offer addr.key)
    (actual : ∀ {f h k ptr t u}, Holds i.body f h c s →
      h.allocate .heap l initial = some (ptr,t) →
      storeFields t ((f.fields.drop dst).take 1) [Radium.Handle.observe ptr] = some u →
      Step ⟨running i c f k,h⟩ (es ++ e.events) ⟨running i e.target f k,u⟩)
    (after : ∀ key, Continues loans i qs e bases
      (patch i.body.fields.length s (List.range' dst 1) [key]) (next key) K scope fee) :
    Executes loans i c ps bases s (Alaya.BI.saved inferInstance offer next)
      K scope (fee.spend (Radium.Heap.LayoutCost l)) := by
  intro f h k gs hold roots types room limit saved protectedFields extra start stack E Φ stage ok kont
  have space := room.space
  rw [HeapEffect.spend_units] at space
  obtain ⟨x,t,layout,created,made⟩ := HeapSlot.create
    (space.mono (m := Radium.Heap.LayoutCost l) (by omega)) valid length pos
  rw [← layout] at room
  obtain ⟨finite,budget⟩ := room.create made
  have small : x.base < Radium.Handle.radix := by
    have last := made.fresh.limit
    change x.base + (x.layout.size : Int) < 18446744073709551615 at last
    unfold Radium.Handle.radix; omega
  let addr : HeapAddress := ⟨x.id,x.base,made.fresh.positive,small,finite⟩
  have fits := bounds addr
  have preserved : PreservesFields f.fields h t := fun _ _ _ live => made.fresh.frame live
  obtain ⟨u,store,ready,keep,shape⟩ := (preserved.restore hold).store write
    ⟨[addr.key],rfl,fits.1,fits.2,trivial⟩ init
  change storeFields t ((f.fields.drop dst).take 1) [Radium.Handle.observe x.loc] = some u at store
  obtain ⟨_,more,go⟩ := after addr.key
  have step : Step ⟨running i c f k,h⟩ (es ++ e.events) ⟨running i e.target f k,u⟩ :=
    actual hold created store
  have auth := Authorized.localStep (i := i) (gs := gs) (k := k)
    (t := u) (d := e.target) (p.permit more hold)
  have frozen : PreservesFields saved h u := PreservesFields.trans
    (fun _ _ _ live => made.fresh.frame live) (.of_keeps keep protectedFields.apart)
  have accept := accepts addr (by
    have last := made.fresh.limit
    change x.base + (x.layout.size : Int) < 18446744073709551615 at last
    change x.base + (l.size : Int) < 18446744073709551616
    rw [← layout]
    omega)
  have active := shape_active shape
  refine authorizedStep step auth (fun _ => Piece.valid_single.mp)
    (HeapStep.create made accept protectedFields hold.ready keep active) _ ?_
  intro child earlier
  rw [← HeapStep.group]
  have give := present x addr rfl layout
  refine Complete.trans (BI.sep_mono_right (Complete.trans BI.sep_assoc.mpr
    (BI.sep_mono_left (Complete.trans (BI.sep_mono_left give)
      (Alaya.BI.resume _ next addr.key)))))
    (go f u k gs ready roots types (budget.change shape) limit saved
      (protectedFields.advance frozen) extra E Φ child ⟨stage,ok,earlier⟩ ?_)
  intro r v trace completed keeps bounded retained ptr
  have effect := Completed.create (Completed.before completed shape) made
  rw [layout] at effect
  exact Complete.trans (kont r v (.cons step auth trace) effect (frozen.trans keeps)
    bounded retained ptr) (Stage.down earlier)

theorem freeBlock (p : TypedStatement loans i c ps a es qs)
    (x : HeapSlot) (payload : Radium.Value → Prop) (same : NoNewFields c e)
    (actual : ∀ {f h k t v}, Holds i.body f h c s → payload v →
      h.free .heap x.loc x.layout = some t →
      Step ⟨running i c f k,h⟩ (es ++ e.events) ⟨running i e.target f k,t⟩)
    (after : Continues loans i qs e bases s P K scope fee) :
    Executes loans i c ps bases s (Memory.owns resources (x.piece payload) ∗ₙ P)
      K scope (fee.spend 0) := by
  intro f h k gs hold roots types room limit saved protectedFields extra start stack E Φ stage ok kont
  rw [BI.sep_assoc.to_eq,HeapStep.group]
  refine BI.pure_elim _ (Complete.trans Jingle.BI.sep_elim_left
    (Complete.trans Jingle.BI.sep_elim_left (HeapStep.inspect limit h x _))) ?_
  intro owned
  obtain ⟨v,live,accept⟩ := owned.1
  obtain ⟨t,freed,gone⟩ := live.release
  have kept := owned.keeps gone
  have ready := (kept.subset protectedFields.visible).restore (hold.same same)
  have frozen := kept.subset protectedFields.saved
  obtain ⟨_,more,go⟩ := after
  have step : Step ⟨running i c f k,h⟩ (es ++ e.events) ⟨running i e.target f k,t⟩ :=
    actual hold accept freed
  have auth := Authorized.localStep (i := i) (gs := gs) (k := k)
    (t := t) (d := e.target) (p.permit more hold)
  refine authorizedStep step auth HeapStep.pinned (HeapStep.release owned gone) _ ?_
  intro child earlier
  refine go f t k gs ready roots types (room.release gone) limit saved
    (protectedFields.advance frozen) extra E Φ child ⟨stage,ok,earlier⟩ ?_
  intro r u trace completed keeps bounded retained ptr
  exact Complete.trans (kont r u (.cons step auth trace) (Completed.release completed gone)
    (frozen.trans keeps) bounded retained ptr) (Stage.down earlier)

end Svr.Logic.Spatial.Executes
