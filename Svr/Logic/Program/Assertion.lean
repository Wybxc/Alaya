import Svr.Logic.Program.Funding
import Svr.Logic.Program.Heap
import Svr.Logic.Memory.Buffer
import Svr.Logic.Program.Spec
import Alaya.Language.Audit

/-! Open statement rules for user assertions. An occurrence in P gives
no authority to advance the machine. Every instruction still needs a
fetched action, an authorized lifetime transition and the heap update.
The continuation sees both the spatial result and the actual trace. -/
namespace Svr.Logic.Spatial
open Svr.Semantics Svr.Rust Svr.Spec Memory Noel Ghost Jingle.Std LifetimeLogic
open scoped Noel.Logic

abbrev Cells (A : Type) := CellPath → Int → Int → A

variable [m : Model]

def cells (bases : Fields) : Cells SpatialProp := fun j i v =>
  match j.project bases i with
  | some x => TypedPlace.cell resources x v
  | none =>
    match j, (Radium.Handle.location i).provenance with
    | .array ty xs, _ =>
      Memory.owns resources ((Buffer.atKey ty i v).piece (Buffer.payload ty i v xs))
    | .allocation ty, .alloc id =>
      if v = 0 then allocation resources id (Radium.Handle.location i).addr ty.layout.size .heap
      else Connectives.pure False
    | _, _ => Connectives.pure False

/-- A return has the same bounds, arity and admissible observations as
a field contract. In particular `!` has no possible returned observation. -/
def Observed (sg : Svr.Rust.Signature) (v : Values) :=
  fits v 0 sg.outputs ∧ v.data.length = sg.outputs.length ∧
    allowedResult sg.resultChoices (v 0)

/-- A suspended caller contributes protected fields and a separate BI
frame R. A provider must return both to its actual continuation. Other
bytes may change when justified by the provider's assertion. -/
def Executes (loans : Schedule) (i : Image) (c : Control) (ps : Permissions)
    (bases : Fields) (s : Values) (P : SpatialProp) (K : Values → SpatialProp)
    (scope : Scope := .full .total) (fee : HeapEffect := .stable) : Prop :=
  ∀ f h k gs, Holds i.body f h c s → f.bases = bases →
    bases.map Field.type = i.body.cfg.signature.slices →
    Funds fee h i.reserve →
    ∀ limit saved, Suspended f limit saved h → ∀ R : SpatialProp,
    let start : Machine := ⟨running i c f k,h⟩
    let stack := ⟨loans,ps⟩ :: gs
    ∀ (E : CoPset) (Φ : Output → SpatialProp) (stage : Stage), stage ∈ scope →
      (∀ r t, Audited start stack ⟨.returning r k,t⟩ gs →
        Completed fee f.first h t →
        PreservesFields saved h t →
        Observed i.body.cfg.signature r.observation →
        Retained i.body.cfg.signature (borrowed i.body f) t r.observation →
        ReturnsValue i.body.cfg.signature (borrowed i.body f) r →
        owns (outside limit t) t gs ∗ₙ K r.observation ∗ₙ R ⊢ₙ stage.check E (.active (.returning r k)) Φ) →
      owns (outside limit h) h stack ∗ₙ P ∗ₙ R ⊢ₙ stage.check E (.active start.config) Φ

def Continues (loans : Schedule) (i : Image) (ps : Permissions) (e : Edge)
    (bases : Fields) (s : Values) (P : SpatialProp) (K : Values → SpatialProp)
    (scope : Scope := .full .total) (fee : HeapEffect := .stable) : Prop :=
  ∃ qs, Permits ps (requests loans e.events) qs ∧ Executes loans i e.target qs bases s P K scope.prior fee

namespace Executes

variable {loans : Schedule} {i : Image} {c : Control} {ps qs : Permissions}
  {s z : Values} {P R : SpatialProp} {K : Values → SpatialProp} {bases : Fields}
  {a : Action} {es : Events} {e : Edge}

variable {scope : Scope} {fee : HeapEffect}

theorem restrict {A} (run : Executes loans i c ps bases s P K scope fee) (sub : A ≤ scope) :
    Executes loans i c ps bases s P K A fee := by
  intro f h k gs hold roots types room limit saved active extra start stack E Φ t ok
  exact run f h k gs hold roots types room limit saved active extra E Φ t (sub ok)

theorem weaken {larger : HeapEffect} (run : Executes loans i c ps bases s P K scope fee)
    (ok : larger.covers fee) : Executes loans i c ps bases s P K scope larger := by
  intro f h k gs hold roots types room limit saved active extra start stack E Φ t mem kont
  exact run f h k gs hold roots types (room.mono (Nat.le_refl _) ok) limit saved active extra
    E Φ t mem fun r u trace e => kont r u trace (e.weaken ok)

theorem strengthen (sub : R ⊢ₙ P) (run : Executes loans i c ps bases s P K scope fee) :
    Executes loans i c ps bases s R K scope fee := by
  intro f h k gs hold roots types room limit saved protectedFields extra start stack E Φ stage ok kont
  exact Complete.trans (BI.sep_mono_right (BI.sep_mono_left sub))
    (run f h k gs hold roots types room limit saved protectedFields extra E Φ stage ok kont)

theorem localStep {src dst trace} (p : TypedStep loans i src s trace dst z)
    (next : Executes loans i dst.control dst.live bases z P K scope.prior fee) :
    Executes loans i src.control src.live bases s P K scope fee := by
  intro f h k gs hold roots types room limit saved protectedFields extra start stack E Φ stage ok kont
  obtain ⟨t,step,auth,ready,frame,shape⟩ := p f h k gs hold
  have stable := Memory.shape_active shape
  have frozen := PreservesFields.of_keeps frame protectedFields.apart
  refine authorizedStep step auth (fun _ => Piece.valid_single.mp)
    (protectedFields.localChange frame stable) _ (fun child earlier => next f t k gs ready roots types
      (room.change shape) limit saved (protectedFields.advance frozen) extra E Φ child ⟨stage,ok,earlier⟩ ?_)
  intro r u trace active keeps bounded retained ptr
  exact Complete.trans (kont r u (.cons step auth trace) (Completed.before active shape)
    (frozen.trans keeps) bounded retained ptr) (Stage.down earlier)

theorem block {src dst trace} (p : TypedBlock loans i src s trace dst z)
    (next : Executes loans i dst.control dst.live bases z P K (trace.foldl (fun B _ => B.prior) scope) fee) :
    Executes loans i src.control src.live bases s P K scope fee := by
  induction p generalizing scope with
  | nil => exact next
  | cons stmt _ ih => exact localStep stmt (ih next)

theorem advance (p : TypedStatement loans i c ps a es qs) (move : Moves i c s es a e z)
    (after : Continues loans i qs e bases z P K scope fee) :
    Executes loans i c ps bases s P K scope fee := by
  obtain ⟨_,more,next⟩ := after
  exact localStep (p.preserve move more) next

theorem ret {xs : List Scalar} (p : TypedStatement loans i c ps (.ret xs) es qs)
    (allowed : Returned i.body.cfg.signature qs)
    (observed : Observed i.body.cfg.signature (values s xs)) :
    Executes loans i c ps bases s (K (values s xs)) K scope fee := by
  intro f h k gs hold _ _ _ limit saved protectedFields extra start stack E Φ stage ok kont
  obtain ⟨read,ptr,out⟩ := hold.exit p.checked
  let r := output i.body.cfg.signature (f.pointers i.body c) (values s xs)
  have step : Step ⟨running i c f k,h⟩ es ⟨.returning r k,h.close f.first⟩ :=
    p.actual hold (by simp [Semantics.advance,read,r])
  have auth := Authorized.pop (i := i) (gs := gs) (k := k)
    (r := r) (p.covers.atPoint p.permits hold) allowed
  exact authorizedStep step auth (fun _ => Piece.valid_single.mp)
    protectedFields.closeChange _ (fun _ earlier => Complete.trans (kont r _ (.cons step auth (.refl _ _)) (Completed.of_eq rfl (fun _ => by rw [Radium.Heap.close_length]; omega))
      protectedFields.pop observed out.retained ptr) (Stage.down earlier))

private theorem group (f : Frame) (h : Radium.Heap) (gs : Accounts) (x : Field) (v : Int)
    (rest : SpatialProp) :
    (owns (outside f h) h gs ∗ₙ field resources x v ∗ₙ rest) =
    ((Memory.owns resources (Indexed.withCell f h x v) ∗ₙ ownedAccounts resources gs) ∗ₙ rest) := by
  rw [owns,Indexed.withCell,← Memory.owns_join,field,← BI.sep_assoc.to_eq]
  exact congrArg (fun q : SpatialProp => q ∗ₙ rest) BI.sep_right_comm.to_eq

private theorem access {f : Frame} {h : Radium.Heap} {gs : Accounts} {x : Field} {v : Int}
    (rest : SpatialProp) :
    owns (outside f h) h gs ∗ₙ field resources x v ∗ₙ rest ⊢ₙ
      Connectives.pure (Available h x ∧ x.load h = some v ∧ outside f h (typed x v)) :=
  Complete.trans (BI.sep_mono (Complete.trans (BI.sep_mono_right BIAffine.drop) BI.sep_emp.mp)
    (Complete.trans (BI.sep_mono_right BIAffine.drop) BI.sep_emp.mp)) (Indexed.locate f h x v)

omit m in
private theorem root {b : Body} {src : Index}
    (types : bases.map Field.type = b.cfg.signature.slices)
    (atSlot : src.slot.element b.cfg.signature.slices = some src.element) (key : Int) :
    ∃ x, (src.path s).project bases key = some x ∧ x.type = src.element := by
  have same : (src.path s).element b.cfg.signature.slices = some src.element := by
    unfold Index.path
    cases h : src.slot <;> rw [h] at atSlot
    · exact atSlot
    · exact atSlot
  cases path : src.path s with
  | slice j =>
    rw [path,CellPath.element,← types,List.getElem?_map] at same
    obtain ⟨x,hx,ty⟩ := Option.map_eq_some_iff.mp same
    exact ⟨elementAt x key,by simp [CellPath.project,hx],ty⟩
  | allocation | array => rw [path,CellPath.element] at same; contradiction
  | member | buffer =>
    rw [path,CellPath.element] at same
    exact ⟨_,rfl,Option.some.inj same⟩

theorem load {dst : Nat} {src : Index} {v : Int}
    (p : TypedStatement loans i c ps (.loadIndex dst src e) es qs)
    (valid : 0 ≤ src.index.eval s ∧ src.index.eval s < src.length.eval s)
    (next : src.element.lo ≤ v ∧ v ≤ src.element.hi → Continues loans i qs e bases
      (patch i.body.fields.length s (List.range' dst 1) [v]) P K scope fee) :
    Executes loans i c ps bases s
      (cells bases (src.path s) (src.index.eval s) v ∗ₙ
        (cells bases (src.path s) (src.index.eval s) v -∗ₙ
          (Connectives.pure (src.element.lo ≤ v ∧ v ≤ src.element.hi) →ₙ P))) K scope fee := by
  intro f h k gs hold roots types room limit saved protectedFields extra start stack E Φ stage ok kont
  obtain ⟨used,slot,write,init⟩ := p.checked
  obtain ⟨x,hx,ty⟩ := root (s := s) (src := src) types slot (src.index.eval s)
  have loc := Indexed.resolve (src := src) hold used (by rw [roots,hx]) ty valid
  simp only [cells,hx,TypedPlace.cell_eq,BI.sep_assoc.to_eq]
  refine BI.pure_elim _ (access _) ?_
  rintro ⟨_,read,_⟩
  have fits : fits (ofFields [v]) 0 [src.element] := by
    have bound := TypedPlace.bounds read
    rw [← ty]; exact ⟨bound.1,bound.2,trivial⟩
  obtain ⟨t,store,ready,keep,shape⟩ := hold.store write ⟨[v],rfl,fits⟩ init
  have stable := Memory.shape_active shape
  change storeFields h ((f.fields.drop dst).take 1) [v] = some t at store
  have typed : src.element.lo ≤ v ∧ v ≤ src.element.hi := ⟨fits.1,fits.2.1⟩
  obtain ⟨_,more,go⟩ := next typed
  have step : Step ⟨running i c f k,h⟩ (es ++ e.events) ⟨running i e.target f k,t⟩ :=
    p.actual hold (by simp [Semantics.advance,loc,read,store,running,follow])
  have auth := Authorized.localStep (i := i) (gs := gs) (k := k)
    (t := t) (d := e.target) (p.permit more hold)
  have frozen := PreservesFields.of_keeps keep protectedFields.apart
  refine authorizedStep step auth (fun _ => Piece.valid_single.mp)
    (protectedFields.localChange keep stable) _ ?_
  intro child earlier
  refine Complete.trans (BI.sep_mono_right (Complete.trans BI.sep_assoc.mpr
    (BI.sep_mono_left (Complete.trans BI.wand_elim_right (BI.pure_imp_elim typed)))))
    (go f t k gs ready roots types (room.change shape) limit saved
      (protectedFields.advance frozen) extra E Φ child ⟨stage,ok,earlier⟩ ?_)
  intro r u trace active keeps bounded retained ptr
  exact Complete.trans (kont r u (.cons step auth trace) (Completed.before active shape)
    (frozen.trans keeps) bounded retained ptr) (Stage.down earlier)

theorem store {dst : Index} {value : Scalar} {v : Int}
    (p : TypedStatement loans i c ps (.storeIndex dst value e) es qs)
    (valid : 0 ≤ dst.index.eval s ∧ dst.index.eval s < dst.length.eval s)
    (fits : dst.element.lo ≤ value.eval s ∧ value.eval s ≤ dst.element.hi)
    (after : Continues loans i qs e bases s P K scope fee) :
    Executes loans i c ps bases s
      (cells bases (dst.path s) (dst.index.eval s) v ∗ₙ
        (cells bases (dst.path s) (dst.index.eval s) (value.eval s) -∗ₙ P)) K scope fee := by
  intro f h k gs hold roots types room limit saved protectedFields extra start stack E Φ stage ok kont
  obtain ⟨used,slot,source,same⟩ := p.checked
  obtain ⟨x,hx,ty⟩ := root (s := s) (src := dst) types slot (dst.index.eval s)
  have loc := Indexed.resolve (src := dst) hold used (by rw [roots,hx]) ty valid
  have read := hold.known.eval (e := value) (fun j hj => source j hj)
  simp only [cells,hx,TypedPlace.cell_eq,BI.sep_assoc.to_eq]
  refine BI.pure_elim _ (access _) ?_
  rintro ⟨live,_,free⟩
  rw [← ty] at fits
  obtain ⟨t,written,fresh,stored,kept,shape⟩ := Memory.store live fits
  have stable := Memory.shape_active shape
  have apart := free.2
  have ready := Indexed.unchanged hold (v := v) (apart.smaller protectedFields.visible) kept same
  have frozen : PreservesFields saved h t := by
    apply PreservesFields.of_keeps kept
    apply Memory.Disjoint.symm
    rintro y hy z hz
    obtain rfl := List.mem_singleton.mp hz
    exact apart y (protectedFields.saved hy)
  obtain ⟨_,more,go⟩ := after
  have step : Step ⟨running i c f k,h⟩ (es ++ e.events) ⟨running i e.target f k,t⟩ :=
    p.actual hold (by simp [Semantics.advance,loc,read,written,running,follow])
  have auth := Authorized.localStep (i := i) (gs := gs) (k := k)
    (t := t) (d := e.target) (p.permit more hold)
  rw [group]
  have pin : ∀ w, Piece.Valid w (Indexed.withCell limit h x v) → w = h :=
    fun _ ok => Piece.valid_single.mp (Piece.valid_join.mp ok).1
  refine authorizedStep step auth pin
    (Indexed.writeChange free fresh stored kept stable) _ ?_
  intro child earlier
  rw [← group]
  refine Complete.trans (BI.sep_mono_right
    (Complete.trans BI.sep_assoc.mpr (BI.sep_mono_left BI.wand_elim_right)))
    (go f t k gs ready roots types (room.change shape) limit saved
      (protectedFields.advance frozen) extra E Φ child ⟨stage,ok,earlier⟩ ?_)
  intro r u trace active keeps bounded retained ptr
  exact Complete.trans (kont r u (.cons step auth trace) (Completed.before active shape)
    (frozen.trans keeps) bounded retained ptr) (Stage.down earlier)

end Executes

run_meta Alaya.Language.audit [``Executes.advance, ``Executes.ret, ``Executes.load, ``Executes.store]

end Svr.Logic.Spatial
