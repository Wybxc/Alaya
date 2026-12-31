import Svr.Logic.Typing.Entry
import Svr.Logic.Typing.Result

/-! Static premises of the local rules. All reads must be justified by
the initialized part of the frame. Arithmetic uses the compiler's physical
word, even if the contract imposes stronger numeric bounds. -/
namespace Svr.Logic
open Svr.Semantics Svr.Rust Memory

def reads : Scalar → List Nat
  | .num _ => []
  | .slot i => [i]
  | .bin _ a b => reads a ++ reads b

def exactFields : Rvalue → List Scalar
  | .fields xs => xs
  | .arithmetic op a b flag =>
    .bin op.op a b :: (if flag then [.num 0] else [])

def Writes (b : Body) (base : Nat) (ts : List ScalarType) :=
  base + ts.length ≤ b.fields.length ∧ (b.fields.drop base).take ts.length = ts

def InitializedAfter (c : Control) (base width : Nat) (e : Edge) :=
  ∀ i ∈ e.target.storage.initialized, i ∈ c.storage.initialized ∨ i ∈ List.range' base width

def NoNewFields (c : Control) (e : Edge) :=
  ∀ i ∈ e.target.storage.initialized, i ∈ c.storage.initialized

def continuations : Resume → List Edge
  | .direct e => [e]
  | .pointer _ cases => cases.map Prod.snd

def CallFits (b : Body) (c : Control) (sg : Signature) (args : List Scalar) (d : Delivery) :=
  (∀ i ∈ args.flatMap reads, i ∈ c.storage.initialized) ∧
  d.loans.Nodup ∧ (∀ i ∈ d.loans, i ∈ c.storage.initialized) ∧
  Selects b.fields d.loans sg.ownedTypes ∧
  lends (frameObjects b) d.loans sg.owners = true ∧
  Selects args sg.tail (d.loans.map Scalar.slot) ∧
  Writes b d.dest d.result ∧ sg.outputs.take d.result.length = d.result ∧
  DeliveryFits b sg d ∧ ∀ e ∈ continuations d.resume, InitializedAfter c d.dest d.result.length e

instance (b c sg args d) : Decidable (CallFits b c sg args d) := by
  unfold CallFits Writes InitializedAfter
  infer_instance

def Checked (b : Body) (c : Control) : Action → Prop
  | .fault => True
  | .ret xs =>
    (∀ i ∈ xs.flatMap reads, i ∈ c.storage.initialized) ∧
    (∀ i ∈ List.range b.cfg.signature.ownedTypes.length, i ∈ c.storage.initialized) ∧
    ReturnFits b c xs ∧ xs.drop b.cfg.signature.resultWidth = (List.range b.cfg.signature.ownedTypes.length).map Scalar.slot
  | .jump e => NoNewFields c e
  | .guard test e => (∀ i ∈ reads test, i ∈ c.storage.initialized) ∧ NoNewFields c e
  | .switch test cases other =>
    (∀ i ∈ reads test, i ∈ c.storage.initialized) ∧ ∀ e ∈ cases.map Prod.snd ++ [other], NoNewFields c e
  | .clear base width e =>
    base + width ≤ b.fields.length ∧
    ∀ i ∈ e.target.storage.initialized, i ∈ c.storage.initialized ∧ i ∉ List.range' base width
  | .assign base ts rhs e =>
    (∀ i ∈ (exactFields rhs).flatMap reads, i ∈ c.storage.initialized) ∧
    Writes b base ts ∧ ts.length = (exactFields rhs).length ∧ InitializedAfter c base ts.length e
  | .loadIndex base src e =>
    (∀ i ∈ reads src.index ++ reads src.length, i ∈ c.storage.initialized) ∧
    b.cfg.signature.slices[src.slot]? = some src.element ∧
    Writes b base [src.element] ∧ InitializedAfter c base 1 e
  | .storeIndex dst v e =>
    (∀ i ∈ reads dst.index ++ reads dst.length, i ∈ c.storage.initialized) ∧
    b.cfg.signature.slices[dst.slot]? = some dst.element ∧
    (∀ i ∈ reads v, i ∈ c.storage.initialized) ∧ NoNewFields c e
  | .call slot args d =>
    match b.imports[slot]? with
    | some sg => CallFits b c sg args d
    | none => False

instance (b c a) : Decidable (Checked b c a) := by
  cases a <;> simp only [Checked,NoNewFields,Writes,InitializedAfter]
  all_goals try split
  all_goals infer_instance

namespace Memory
variable {h t : Radium.Heap} {xs : Fields} {init : List Nat} {s : Values} {b : Body} {c : Control} {f : Frame}

theorem Knows.eval (k : Knows h xs init s) {e : Scalar} (used : reads e ⊆ init) :
    evaluate h xs e = some (e.eval s) := by
  induction e with
  | num => rfl
  | slot i => exact k i (used (by simp [reads]))
  | bin op a b la lb =>
    have left := la (fun _ h => used (by simp [reads,h]))
    have right := lb (fun _ h => used (by simp [reads,h]))
    simp [evaluate,left,right,Scalar.eval]

theorem Knows.operands (k : Knows h xs init s) {es : List Scalar} (used : es.flatMap reads ⊆ init) :
    Semantics.operands h xs es = some (values s es) := by
  have all : es.mapM (evaluate h xs) = some (es.map (Scalar.eval s)) := by
    refine traverse.mpr ⟨by simp, ?_⟩
    intro j e hx
    have sub : reads e ⊆ init := fun _ h => used
      (List.mem_flatMap.mpr ⟨e,List.mem_of_getElem? hx,h⟩)
    simp [k.eval sub,hx]
  simp [Semantics.operands,values,all]

theorem assign_exact {rhs : Rvalue} {ts : List ScalarType}
    (k : Knows h xs init s) (used : (exactFields rhs).flatMap reads ⊆ init)
    (native : Representable ts) (width : ts.length = (exactFields rhs).length)
    (ok : fits (values s (exactFields rhs)) 0 ts) :
    rhs.eval h xs ts = some (values s (exactFields rhs)) := by
  cases rhs with
  | fields es => exact k.operands used
  | arithmetic op a b flag =>
    cases ts with
    | nil => simp [exactFields] at width
    | cons ty ts =>
      have valid : ty.word.contains (op.op.apply (a.eval s) (b.eval s)) = true := by
        apply (native ty (by simp)).encoded
        simpa [values, exactFields, Scalar.eval, ofFields, Values.get] using And.intro ok.1 ok.2.1
      have la : reads a ⊆ init := fun _ h => used (by simp [exactFields,reads,h])
      have lb : reads b ⊆ init := fun _ h => used (by simp [exactFields,reads,h])
      cases flag <;>
        simp [Rvalue.eval, k.eval la, k.eval lb, exactFields,values, Scalar.eval,
          Radium.IntType.overflowing_of_fits valid]

theorem Holds.length (a : Holds b f h c s) : f.fields.length = b.fields.length := by
  simpa using congrArg List.length a.types

theorem Holds.same (a : Holds b f h c s) {e : Edge} (eq : NoNewFields c e) : Holds b f h e.target s :=
  ⟨a.types,a.ready,a.known.subset (fun i hi => eq i hi),a.old,a.placed⟩

theorem Holds.clear (a : Holds b f h c s) {base width : Nat} {e : Edge}
    (ok : Checked b c (.clear base width e)) :
    ∃ t, clearFields h ((f.fields.drop base).take width) = some t ∧
      Holds b f t e.target s ∧ Keeps h t f.fields ∧ t.active = h.active := by
  have sel := slice f.fields base width (a.length.symm ▸ ok.1)
  obtain ⟨t,zero,ready,kept,shape⟩ := clearFields_rule (sel.ready a.ready List.nodup_range')
  exact ⟨t,zero,⟨a.types,sel.restore a.ready ready kept,
    Knows.cleared a.known a.ready sel kept ok.2,a.old,a.placed⟩,kept.weaken sel.subset,shape_active shape⟩

theorem Holds.store (a : Holds b f h c s) {base : Nat} {ts : List ScalarType} {e : Edge} {vs : List Int}
    (wt : Writes b base ts) (len : vs.length = ts.length) (ok : fits (ofFields vs) 0 ts)
    (after : InitializedAfter c base ts.length e) :
    ∃ t, storeFields h ((f.fields.drop base).take ts.length) vs = some t ∧
      Holds b f t e.target (patch b.fields.length s (List.range' base ts.length) vs) ∧
      Keeps h t f.fields ∧ t.active = h.active := by
  have sel := slice f.fields base ts.length (a.length.symm ▸ wt.1)
  have types : ((f.fields.drop base).take ts.length).map Field.type = ts := by
    rw [List.map_take,List.map_drop,a.types,wt.2]
  have count : vs.length = ((f.fields.drop base).take ts.length).length := by simp [sel.1,len]
  obtain ⟨t,write,ready,reads,kept,shape⟩ := storeFields_rule (sel.ready a.ready List.nodup_range')
    count (by rw [types]; exact ok)
  exact ⟨t,write,⟨a.types,sel.restore a.ready ready kept,
    Knows.changed a.known a.ready sel kept reads after a.length,a.old,a.placed⟩,
    kept.weaken sel.subset,shape_active shape⟩

theorem Holds.assign (a : Holds b f h c s) {base : Nat} {ts : List ScalarType} {rhs : Rvalue} {e : Edge}
    (check : Checked b c (.assign base ts rhs e))
    (ok : fits (values s (exactFields rhs)) 0 ts) :
    ∃ t, (rhs.eval h f.fields ts).bind (fun r =>
        storeFields h ((f.fields.drop base).take ts.length) r.data) = some t ∧
      Holds b f t e.target (patch b.fields.length s (List.range' base ts.length)
        (values s (exactFields rhs)).data) ∧ Keeps h t f.fields ∧ t.active = h.active := by
  obtain ⟨used,wt,len,after⟩ := check
  have native : Representable ts := by
    intro ty hty
    have mem : ty ∈ b.fields := List.mem_of_mem_drop
      (List.mem_of_mem_take (wt.2.symm ▸ hty : ty ∈ (b.fields.drop base).take ts.length))
    exact a.ready.native ty (a.types.symm ▸ mem)
  have compute := assign_exact a.known (fun i hi => used i hi) native len ok
  obtain ⟨t,store,rest⟩ := a.store (vs := (values s (exactFields rhs)).data) wt
    (by simp [values, ofFields, len]) ok after
  exact ⟨t,by simp [compute,store],rest⟩

end Memory
end Svr.Logic
