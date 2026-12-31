import Svr.Logic.Derived.Primitive

/-! At a return the value observation is accompanied by ownership of
the very same lent fields and a frame condition on all older bytes. -/
namespace Svr.Logic.Memory
open Svr.Semantics Svr.Rust

def borrowed (b : Body) (f : Frame) := f.fields.take b.cfg.signature.ownedTypes.length

structure Retained (sg : Signature) (loans : Fields) (t : Radium.Heap) (r : Values) : Prop where
  ready : Ready t loans
  types : loans.map Field.type = sg.ownedTypes
  contents : loadFields t loans = some (r.data.drop sg.resultWidth)

structure Exit (b : Body) (f : Frame) (h : Radium.Heap)
    (r : Values) (t : Radium.Heap) : Prop where
  retained : Retained b.cfg.signature (borrowed b f) t r
  kept : Preserved f.first f.fields h t
  restored : t.active = (h.close f.span).active

structure Delivered (image : Image) (h : Radium.Heap) (loans : Fields)
    (r : Values) (t : Radium.Heap) : Prop where
  retained : Retained image.body.cfg.signature loans t r
  kept : Keeps h t loans
  restored : t.active = h.active

variable {b : Body} {f : Frame} {h t u : Radium.Heap} {r s : Values}

theorem Exit.before (out : Exit b f t r u) (frame : Keeps h t f.fields)
    (same : t.active = h.active) : Exit b f h r u :=
  ⟨out.retained,Preserved.then_keeps out.kept frame,
    out.restored.trans (Radium.Heap.close_congr same _)⟩

theorem Entered.finish {image : Image} {loans : Fields} (entry : Entered image.body s h loans f t)
    (out : Exit image.body f t r u) : Delivered image h loans r u := by
  refine ⟨?_,entry.frame out.kept,out.restored.trans entry.restore⟩
  rw [← entry.borrowed]; exact out.retained

theorem Holds.exit {c : Control} {xs : List Scalar} (a : Holds b f h c s)
    (ok : Checked b c (.ret xs)) :
    operands h f.fields xs = some (values s xs) ∧
    ReturnsValue b.cfg.signature (borrowed b f)
      (output b.cfg.signature (f.pointers b c) (values s xs)) ∧
    Exit b f h (values s xs) (h.close f.span) := by
  obtain ⟨read,known,result,tail⟩ := ok
  have size : b.cfg.signature.ownedTypes.length ≤ f.fields.length := by
    rw [a.length]; simp [Body.fields,CFG.fieldTypes]
  have sel := firstFields size
  have live := sel.ready a.ready List.nodup_range
  have lent := Knows.select a.known sel (fun i hi => known i hi)
  have after : Ready (h.close f.span) (borrowed b f) := by
    refine ⟨?_,live.apart⟩
    intro x hx
    obtain ⟨native,v,r⟩ := live.valid x hx
    exact ⟨native,v,r.close (a.old x hx)⟩
  refine ⟨Knows.operands a.known (fun i hi => read i hi),result.output s a.placed a.types sel,
    ⟨⟨after,?_,?_⟩,?_,rfl⟩⟩
  · rw [borrowed, List.map_take,a.types, Body.fields,CFG.fieldTypes,List.take_left]
  · have eq : (values s xs).data.drop b.cfg.signature.resultWidth =
        (List.range b.cfg.signature.ownedTypes.length).map s.get := by
      simp [values,ofFields, ← List.map_drop, tail,Function.comp_def,Scalar.eval]
    rw [eq]
    obtain ⟨len,all⟩ := traverse.mp lent
    refine traverse.mpr ⟨len,?_⟩
    intro j x hx
    obtain ⟨_,v,r⟩ := live.valid x (List.mem_of_getElem? hx)
    have atClose := r.close (span := f.span) (a.old _ (List.mem_of_getElem? hx))
    rw [← all j x hx]
    simp [Field.load,atClose.read,r.read]
  · intro reg v old atH _
    exact atH.close old

theorem select_inputs {args : List Scalar} {ids tail : List Nat}
    (matchesArgs : Selects args tail (ids.map Scalar.slot)) :
    tail.map (values s args).get = ids.map s.get := by
  apply List.ext_getElem?
  intro j
  have len := matchesArgs.1
  simp only [List.length_map] at len
  by_cases lt : j < tail.length
  · have src := List.getElem?_eq_getElem lt
    have out := List.getElem?_eq_getElem (show j < ids.length by omega)
    have eq := matchesArgs.2 _ _ src
    simp [values,Values.get,ofFields,src,eq,out,Scalar.eval]
  · simp [lt,show ids.length ≤ j by omega]

theorem Holds.lend {c : Control} {sg : Signature} {args : List Scalar} {d : Delivery}
    (a : Holds b f h c s) (check : CallFits b c sg args d) :
    operands h f.fields args = some (values s args) ∧
      ∃ lent, chooseFields f.fields d.loans = some lent ∧ Supplies sg h lent (values s args) := by
  obtain ⟨used,unique,all,typed,views,assoc,_⟩ := check
  obtain ⟨lent,sel,types⟩ := selectTypes a.types typed
  refine ⟨Knows.operands a.known (fun i hi => used i hi),lent, choose_iff.mpr sel,
    ⟨sel.ready a.ready unique,types,?_,a.placed.lend views (choose_iff.mpr sel)⟩⟩
  rw [select_inputs assoc]
  exact Knows.select a.known sel (fun i hi => all i hi)

end Svr.Logic.Memory

namespace Svr.Logic
open Svr.Semantics Svr.Rust Memory

/-- The callee has already updated the lent fields. Only its by-value
result is stored when the caller resumes. -/
def resumed (n : Nat) (s : Values) (d : Delivery) (width : Nat) (r : Values) :=
  let z := patch n s d.loans (r.data.drop width)
  patch n z (List.range' d.dest d.result.length) (r.data.take d.result.length)

theorem Memory.Holds.resumeOn {b c f h s} (a : Holds b f h c s)
    {image : Image} {args : List Scalar} {d : Delivery} {lent : Fields}
    {r : Values} {t : Radium.Heap} {e : Edge}
    (check : CallFits b c image.body.cfg.signature args d)
    (choice : e ∈ continuations d.resume) (fields : chooseFields f.fields d.loans = some lent)
    (retained : Retained image.body.cfg.signature lent t r) (kept : KeepsOn h t f.fields lent) (valid : fits r 0 image.body.cfg.signature.outputs)
    (arity : r.data.length = image.body.cfg.signature.outputs.length) :
    ∃ u, storeFields t ((f.fields.drop d.dest).take d.result.length)
        (r.data.take d.result.length) = some u ∧
      Holds b f u e.target (resumed b.fields.length s d image.body.cfg.signature.resultWidth r) ∧
      Keeps t u f.fields ∧ Shape u = Shape t := by
  obtain ⟨_,_,_,_,_,_,wt,layout,_,arms⟩ := check
  have sel := choose_iff.mp fields
  have ready := sel.restore a.ready retained.ready kept
  have known := Knows.changed a.known a.ready sel kept retained.contents
    (next := c.storage.initialized) (fun _ hi => .inl hi) a.length
  have after : Holds b f t c _ := ⟨a.types,ready,known,a.old,a.placed⟩
  have count : (r.data.take d.result.length).length = d.result.length := by
    have size := congrArg List.length layout
    simp only [List.length_take] at size ⊢
    omega
  obtain ⟨u,store,holds,frame,sz⟩ := after.store wt
    ⟨_,count,fits_take valid layout⟩ (arms e choice)
  exact ⟨u,store,holds,frame,sz⟩

theorem Memory.Holds.resume {b c f h s} (a : Holds b f h c s)
    {image : Image} {args : List Scalar} {d : Delivery} {lent : Fields}
    {r : Values} {t : Radium.Heap} {e : Edge}
    (check : CallFits b c image.body.cfg.signature args d)
    (choice : e ∈ continuations d.resume) (fields : chooseFields f.fields d.loans = some lent)
    (result : Delivered image h lent r t) (valid : fits r 0 image.body.cfg.signature.outputs)
    (arity : r.data.length = image.body.cfg.signature.outputs.length) :
    ∃ u, storeFields t ((f.fields.drop d.dest).take d.result.length)
        (r.data.take d.result.length) = some u ∧
      Holds b f u e.target (resumed b.fields.length s d image.body.cfg.signature.resultWidth r) ∧
      Keeps h u f.fields ∧ u.active = h.active := by
  obtain ⟨u,store,holds,frame,sz⟩ := a.resumeOn check choice fields result.retained
    (Keeps.onFields result.kept) valid arity
  have sel := choose_iff.mp fields
  refine ⟨u,store,holds,?_,(shape_active sz).trans result.restored⟩
  intro reg v atH apart
  exact frame (result.kept atH (fun x hx => apart x (sel.subset hx))) apart

end Svr.Logic
