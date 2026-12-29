import Svr.Logic.Primitive

/-! At a return the value observation is accompanied by ownership of
the very same lent fields and a frame condition on all older bytes. -/
namespace Svr.Logic.Memory
open Svr.Semantics Svr.Rust

def borrowed (b : Body) (f : Frame) := f.fields.take b.cfg.signature.ownedTypes.length

structure Retained (sg : Signature) (loans : Fields) (t : Radium.Heap) (r : Values) : Prop where
  ready : Ready t loans
  types : loans.map Field.type = sg.ownedTypes
  contents : loadFields t loans = some (r.data.drop sg.resultWidth)

structure Exit (b : Body) (f : Frame) (h : Radium.Heap) (limit : Nat)
    (r : Values) (t : Radium.Heap) : Prop where
  retained : Retained b.cfg.signature (borrowed b f) t r
  kept : Preserved f.first f.fields h t
  spent : t.high ≤ h.high + limit

structure Delivered (image : Image) (h : Radium.Heap) (loans : Fields)
    (r : Values) (t : Radium.Heap) : Prop where
  retained : Retained image.body.cfg.signature loans t r
  kept : Keeps h t loans
  spent : t.high ≤ h.high + image.cost

variable {b : Body} {f : Frame} {h t u : Radium.Heap} {limit cost : Nat} {r s : Values}

theorem Exit.le (out : Exit b f h limit r t) (le : limit ≤ cost) : Exit b f h cost r t :=
  ⟨out.retained,out.kept,by have := out.spent; omega⟩

theorem Exit.before (out : Exit b f t limit r u) (frame : Keeps h t f.fields)
    (spent : t.high ≤ h.high + cost) : Exit b f h (cost + limit) r u :=
  ⟨out.retained,Preserved.then_keeps out.kept frame,by have := out.spent; omega⟩

theorem Entered.finish {image : Image} {loans : Fields} (entry : Entered image.body s h loans f t)
    (out : Exit image.body f t (image.body.height * importsCost image.targets) r u) :
    Delivered image h loans r u := by
  refine ⟨?_,entry.frame out.kept,?_⟩
  · rw [← entry.borrowed]; exact out.retained
  · rw [cost_eq]
    have := out.spent
    have := entry.spent
    omega

theorem Holds.exit {c : Control} {xs : List Scalar} (a : Holds b f h c s)
    (ok : Checked b c (.ret xs)) :
    operands h f.fields xs = some (values s xs) ∧
    Exit b f h limit (values s xs) (h.close f.first) := by
  obtain ⟨read,known,tail⟩ := ok
  have size : b.cfg.signature.ownedTypes.length ≤ f.fields.length := by
    rw [a.length]; simp [Body.fields,CFG.fieldTypes]
  have sel := firstFields size
  have live := sel.ready a.ready List.nodup_range
  have lent := Knows.select a.known sel (fun i hi => known i hi)
  have after : Ready (h.close f.first) (borrowed b f) := by
    refine ⟨?_,live.apart⟩
    intro x hx
    obtain ⟨native,v,r⟩ := live.valid x hx
    exact ⟨native,v,r.close (a.old x hx)⟩
  refine ⟨Knows.operands a.known (fun i hi => read i hi),⟨⟨after,?_,?_⟩,?_,by simp⟩⟩
  · rw [borrowed, List.map_take,a.types, Body.fields,CFG.fieldTypes,List.take_left]
  · have eq : (values s xs).data.drop b.cfg.signature.resultWidth =
        (List.range b.cfg.signature.ownedTypes.length).map s.get := by
      simp [values,ofFields, ← List.map_drop, tail,Function.comp_def,Scalar.eval]
    rw [eq]
    obtain ⟨len,all⟩ := traverse.mp lent
    refine traverse.mpr ⟨len,?_⟩
    intro j x hx
    obtain ⟨_,v,r⟩ := live.valid x (List.mem_of_getElem? hx)
    have atClose := r.close (a.old _ (List.mem_of_getElem? hx))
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
  obtain ⟨used,unique,all,typed,assoc,_⟩ := check
  obtain ⟨lent,sel,types⟩ := selectTypes a.types typed
  refine ⟨Knows.operands a.known (fun i hi => used i hi),lent, choose_iff.mpr sel,
    ⟨sel.ready a.ready unique,types,?_⟩⟩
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
      Keeps h u f.fields ∧ u.high ≤ h.high + image.cost := by
  obtain ⟨_,_,_,_,_,wt,layout,arms⟩ := check
  have sel := choose_iff.mp fields
  have ready := sel.restore a.ready result.retained.ready result.kept
  have known := Knows.changed a.known a.ready sel result.kept result.retained.contents
    (next := c.storage.initialized) (fun _ hi => .inl hi) a.length
  have after : Holds b f t c _ := ⟨a.types,ready,known,a.old⟩
  have count : (r.data.take d.result.length).length = d.result.length := by
    have size := congrArg List.length layout
    simp only [List.length_take] at size ⊢
    omega
  obtain ⟨u,store,holds,frame,sz⟩ := after.store wt count (fits_take valid layout) (arms e choice)
  refine ⟨u,store,holds,?_,sz ▸ result.spent⟩
  intro reg v atH apart
  exact frame (result.kept atH (fun x hx => apart x (sel.subset hx))) apart

end Svr.Logic
