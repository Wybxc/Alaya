import Svr.Logic.Typing.Operand
import Svr.Logic.Typing.Entry
import Svr.Logic.Typing.Result

/-! Static premises of the local rules. All reads must be justified by
the initialized part of the frame. Arithmetic uses the compiler's physical
word, even if the contract imposes stronger numeric bounds. -/
namespace Svr.Logic
open Svr.Semantics Svr.Rust Memory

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
  | .rmw _ base ty arg dest e =>
    (∀ i ∈ reads arg, i ∈ c.storage.initialized) ∧ base ∈ c.storage.initialized ∧
    Rmw.Supported ty ∧ Writes b base [ty] ∧ Writes b dest [ty] ∧ base ≠ dest ∧
    InitializedAfter c dest 1 e
  | .allocArray base ty count e =>
    (∀ i ∈ reads count, i ∈ c.storage.initialized) ∧
    Writes b base [.rawAddress] ∧ InitializedAfter c base 1 e ∧
    ty.Representable ∧ ty.layout.physical.wellFormed = true ∧ 0 < ty.layout.size ∧ ty.isAddress = false
  | .copyArray _ src dst count e =>
    (∀ i ∈ reads src, i ∈ c.storage.initialized) ∧
    (∀ i ∈ reads dst, i ∈ c.storage.initialized) ∧
    (∀ i ∈ reads count, i ∈ c.storage.initialized) ∧ NoNewFields c e
  | .freeArray _ ptr count e =>
    (∀ i ∈ reads ptr ++ reads count, i ∈ c.storage.initialized) ∧ NoNewFields c e
  | .allocate base ty z e =>
    (∀ i ∈ reads z, i ∈ c.storage.initialized) ∧
    Writes b base [.address false] ∧ InitializedAfter c base 1 e ∧
    ty.Representable ∧ ty.layout.physical.wellFormed = true ∧ 0 < ty.layout.size
  | .release _ _ key e =>
    (∀ i ∈ reads key, i ∈ c.storage.initialized) ∧ NoNewFields c e
  | .formIndex dst _ base index e =>
    (∀ i ∈ reads base, i ∈ c.storage.initialized) ∧
    (∀ i ∈ reads index, i ∈ c.storage.initialized) ∧
    Writes b dst [.address false] ∧ InitializedAfter c dst 1 e
  | .loadIndex base src e =>
    (∀ i ∈ reads src.slot.base ++ (reads src.index ++ reads src.length), i ∈ c.storage.initialized) ∧
    src.slot.element b.cfg.signature.slices = some src.element ∧
    Writes b base [src.element] ∧ InitializedAfter c base 1 e
  | .storeIndex dst v e =>
    (∀ i ∈ reads dst.slot.base ++ (reads dst.index ++ reads dst.length), i ∈ c.storage.initialized) ∧
    dst.slot.element b.cfg.signature.slices = some dst.element ∧
    (∀ i ∈ reads v, i ∈ c.storage.initialized) ∧ NoNewFields c e
  | .call slot args d =>
    match b.imports[slot]? with
    | some sg => CallFits b c sg args d
    | none => False

instance (b c a) : Decidable (Checked b c a) := by
  cases a <;> simp only [Checked,NoNewFields,Writes,InitializedAfter]
  all_goals try split
  all_goals infer_instance

def rmwSafe (ty : ScalarType) (old arg : Int) : Prop :=
  (ty.lo ≤ old ∧ old ≤ ty.hi) ∧ (ty.lo ≤ arg ∧ arg ≤ ty.hi)

def rmwState (size : Nat) (s : Values) (op : Rmw) (base : Nat) (ty : ScalarType)
    (arg : Scalar) (dest : Nat) : Values :=
  let next := op.next ty (s base) (arg.eval s)
  patch size (patch size s [base] [next]) [dest] [s base]

namespace Memory
variable {h t : Radium.Heap} {xs : Fields} {init : List Nat} {s : Values} {b : Body} {c : Control} {f : Frame}

theorem Holds.length (a : Holds b f h c s) : f.fields.length = b.fields.length := by
  simpa using congrArg List.length a.types

theorem Holds.same (a : Holds b f h c s) {e : Edge} (eq : NoNewFields c e) : Holds b f h e.target s :=
  ⟨a.types,a.ready,a.known.subset (fun i hi => eq i hi),a.old,a.placed⟩

theorem Holds.clear (a : Holds b f h c s) {base width : Nat} {e : Edge}
    (ok : Checked b c (.clear base width e)) :
    ∃ t, clearFields h ((f.fields.drop base).take width) = some t ∧
      Holds b f t e.target s ∧ Keeps h t f.fields ∧ Shape t = Shape h := by
  have sel := slice f.fields base width (a.length.symm ▸ ok.1)
  obtain ⟨t,zero,ready,kept,shape⟩ := clearFields_rule (sel.ready a.ready List.nodup_range')
  exact ⟨t,zero,⟨a.types,sel.restore a.ready ready kept.onFields,
    Knows.cleared a.known a.ready sel kept.onFields ok.2,a.old,a.placed⟩,kept.weaken sel.subset,shape⟩

theorem Holds.store (a : Holds b f h c s) {base : Nat} {ts : List ScalarType} {e : Edge}
    (wt : Writes b base ts) (v : TypedValue ts)
    (after : InitializedAfter c base ts.length e) :
    ∃ t, storeFields h ((f.fields.drop base).take ts.length) v.data = some t ∧
      Holds b f t e.target (patch b.fields.length s (List.range' base ts.length) v.data) ∧
      Keeps h t f.fields ∧ Shape t = Shape h := by
  have sel := slice f.fields base ts.length (a.length.symm ▸ wt.1)
  have types : ((f.fields.drop base).take ts.length).map Field.type = ts := by
    rw [List.map_take,List.map_drop,a.types,wt.2]
  have count : v.data.length = ((f.fields.drop base).take ts.length).length := by simp [sel.1,v.width]
  obtain ⟨t,write,ready,reads,kept,shape⟩ := storeFields_rule (sel.ready a.ready List.nodup_range')
    count (by rw [types]; exact v.valid)
  exact ⟨t,write,⟨a.types,sel.restore a.ready ready kept.onFields,
    Knows.changed a.known a.ready sel kept.onFields reads after a.length,a.old,a.placed⟩,
    kept.weaken sel.subset,shape⟩

theorem Holds.assign (a : Holds b f h c s) {base : Nat} {ts : List ScalarType} {rhs : Rvalue} {e : Edge}
    (check : Checked b c (.assign base ts rhs e))
    (ok : fits (values s (exactFields rhs)) 0 ts) :
    ∃ t, (rhs.eval h f.fields ts).bind (fun r =>
        storeFields h ((f.fields.drop base).take ts.length) r.data) = some t ∧
      Holds b f t e.target (patch b.fields.length s (List.range' base ts.length)
        (values s (exactFields rhs)).data) ∧ Keeps h t f.fields ∧ Shape t = Shape h := by
  obtain ⟨used,wt,len,after⟩ := check
  have native : Representable ts := by
    intro ty hty
    have mem : ty ∈ b.fields := List.mem_of_mem_drop
      (List.mem_of_mem_take (wt.2.symm ▸ hty : ty ∈ (b.fields.drop base).take ts.length))
    exact a.ready.native ty (a.types.symm ▸ mem)
  have typed : TypedRvalue c.storage.initialized s rhs ts := ⟨fun i hi => used i hi,native,len,ok⟩
  have compute := assign_exact a.known typed
  obtain ⟨t,store,rest⟩ := a.store wt typed.value after
  exact ⟨t,by rw [compute]; exact store,rest⟩

end Memory
end Svr.Logic
