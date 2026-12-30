import Svr.Logic.Program.Indexed
import Svr.Logic.Program.Spec
import Alaya.Language.Audit

/-! Open statement rules for user assertions. An occurrence in P gives
no authority to advance the machine. Every instruction still needs a
fetched action, an authorized lifetime transition and the heap update.
The continuation sees both the spatial result and the actual trace. -/
namespace Svr.Logic.Spatial
open Svr.Semantics Svr.Rust Svr.Spec Memory Noel Ghost Jingle.Std LifetimeLogic
open scoped Noel.Logic

abbrev Cells (A : Type) := Nat → Int → Int → A

variable [m : Model]

def cells (bases : Fields) : Cells SpatialProp := fun j i v =>
  match bases[j]? with
  | some root => field resources (elementAt root i) v
  | none => Connectives.pure False

/-- An arbitrary assertion in the current client's model. The returned
heap can differ in the cells justified by this assertion, so a blanket
preservation claim on all bytes outside the finite frame would be false. -/
def Executes (loans : Schedule) (i : Image) (c : Control) (ps : Permissions)
    (bases : Fields) (s : Values) (P : SpatialProp) (K : Values → SpatialProp) : Prop :=
  ∀ f h k gs, Holds i.body f h c s → f.bases = bases →
    bases.map Field.type = i.body.cfg.signature.slices →
    let start : Machine := ⟨running i c f k,h⟩
    let stack := ⟨loans,ps⟩ :: gs
    ∀ (E : CoPset) (Φ : Output → SpatialProp),
      (∀ r t, Audited start stack ⟨.returning r k,t⟩ gs →
        t.active = (h.close f.first).active →
        Retained i.body.cfg.signature (borrowed i.body f) t r.observation →
        ReturnsValue i.body.cfg.signature (borrowed i.body f) r →
        owns (outside f) t gs ∗ₙ K r.observation ⊢ₙ twp world E (.active (.returning r k)) Φ) →
      owns (outside f) h stack ∗ₙ P ⊢ₙ twp world E (.active start.config) Φ

def Continues (loans : Schedule) (i : Image) (ps : Permissions) (e : Edge)
    (bases : Fields) (s : Values) (P : SpatialProp) (K : Values → SpatialProp) : Prop :=
  ∃ qs, Permits ps (requests loans e.events) qs ∧ Executes loans i e.target qs bases s P K

namespace Executes

variable {loans : Schedule} {i : Image} {c : Control} {ps qs : Permissions}
  {s z : Values} {P R : SpatialProp} {K : Values → SpatialProp} {bases : Fields}
  {a : Action} {es : Events} {e : Edge}

theorem strengthen (sub : R ⊢ₙ P) (run : Executes loans i c ps bases s P K) :
    Executes loans i c ps bases s R K := by
  intro f h k gs hold roots types start stack E Φ kont
  exact Complete.trans (BI.sep_mono_right sub) (run f h k gs hold roots types E Φ kont)

theorem advance (p : Instruction loans i c ps a es qs) (move : Moves i c s es a e z)
    (after : Continues loans i qs e bases z P K) :
    Executes loans i c ps bases s P K := by
  intro f h k gs hold roots types start stack E Φ kont
  obtain ⟨_,more,next⟩ := after
  obtain ⟨t,action,ready,frame,stable⟩ := move f h k hold
  have step := p.actual hold action
  have auth := Authorized.localStep (i := i) (gs := gs) (k := k)
    (t := t) (d := e.target) (p.permit more hold)
  refine authorizedStep step auth (fun _ => Piece.valid_single.mp)
    (Indexed.localChange frame stable) P (next f t k gs ready roots types E Φ ?_)
  intro r u trace active retained ptr
  exact kont r u (.cons step auth trace) (active.trans (Radium.Heap.close_congr stable _)) retained ptr

theorem ret {xs : List Scalar} (p : Instruction loans i c ps (.ret xs) es qs)
    (allowed : Returned i.body.cfg.signature qs) :
    Executes loans i c ps bases s (K (values s xs)) K := by
  intro f h k gs hold _ _ start stack E Φ kont
  obtain ⟨read,ptr,out⟩ := hold.exit p.checked
  let r := output i.body.cfg.signature (f.pointers i.body c) (values s xs)
  have step : Step ⟨running i c f k,h⟩ es ⟨.returning r k,h.close f.first⟩ :=
    p.actual hold (by simp [Semantics.advance,read,r])
  have auth := Authorized.pop (i := i) (gs := gs) (k := k)
    (r := r) (p.covers.atPoint p.permits hold) allowed
  exact authorizedStep step auth (fun _ => Piece.valid_single.mp)
    (Indexed.close h f) _ (kont r _ (.cons step auth (.refl _ _)) rfl out.retained ptr)

private theorem group (f : Frame) (h : Radium.Heap) (gs : Accounts) (x : Field) (v : Int)
    (rest : SpatialProp) :
    (owns (outside f) h gs ∗ₙ field resources x v ∗ₙ rest) =
    ((Memory.owns resources (Indexed.withCell f h x v) ∗ₙ ownedAccounts resources gs) ∗ₙ rest) := by
  rw [owns,Indexed.withCell,← Memory.owns_join,field,← BI.sep_assoc.to_eq]
  exact congrArg (fun q : SpatialProp => q ∗ₙ rest) BI.sep_right_comm.to_eq

private theorem access {f : Frame} {h : Radium.Heap} {gs : Accounts} {x : Field} {v : Int}
    (rest : SpatialProp) :
    owns (outside f) h gs ∗ₙ field resources x v ∗ₙ rest ⊢ₙ
      Connectives.pure (Available h x ∧ x.load h = some v ∧ outside f (typed x v)) :=
  Complete.trans (BI.sep_mono (Complete.trans (BI.sep_mono_right BIAffine.drop) BI.sep_emp.mp)
    (Complete.trans (BI.sep_mono_right BIAffine.drop) BI.sep_emp.mp)) (Indexed.locate f h x v)

omit m in
private theorem root {b : Body} {src : Index}
    (types : bases.map Field.type = b.cfg.signature.slices)
    (atSlot : b.cfg.signature.slices[src.slot]? = some src.element) :
    ∃ x, bases[src.slot]? = some x ∧ x.type = src.element := by
  rw [← types,List.getElem?_map] at atSlot
  exact Option.map_eq_some_iff.mp atSlot

theorem load {dst : Nat} {src : Index} {v : Int}
    (p : Instruction loans i c ps (.loadIndex dst src e) es qs)
    (valid : 0 ≤ src.index.eval s ∧ src.index.eval s < src.length.eval s)
    (next : src.element.lo ≤ v ∧ v ≤ src.element.hi → Continues loans i qs e bases
      (patch i.body.fields.length s (List.range' dst 1) [v]) P K) :
    Executes loans i c ps bases s
      (cells bases src.slot (src.index.eval s) v ∗ₙ
        (cells bases src.slot (src.index.eval s) v -∗ₙ
          (Connectives.pure (src.element.lo ≤ v ∧ v ≤ src.element.hi) →ₙ P))) K := by
  intro f h k gs hold roots types start stack E Φ kont
  obtain ⟨used,slot,write,init⟩ := p.checked
  obtain ⟨x,hx,ty⟩ := root (src := src) types slot
  have loc := Indexed.resolve (src := src) hold used (by rw [roots,hx]) ty valid
  simp only [cells,hx]
  refine BI.pure_elim _ (access _) ?_
  rintro ⟨_,read,_⟩
  have fits : fits (ofFields [v]) 0 [src.element] := by
    have bound := Indexed.bounds read
    rw [← ty]; exact ⟨bound.1,bound.2,trivial⟩
  obtain ⟨t,store,ready,keep,stable⟩ := hold.store write rfl fits init
  change storeFields h ((f.fields.drop dst).take 1) [v] = some t at store
  have typed : src.element.lo ≤ v ∧ v ≤ src.element.hi := ⟨fits.1,fits.2.1⟩
  obtain ⟨_,more,go⟩ := next typed
  have step : Step ⟨running i c f k,h⟩ (es ++ e.events) ⟨running i e.target f k,t⟩ :=
    p.actual hold (by simp [Semantics.advance,loc,read,store,running,follow])
  have auth := Authorized.localStep (i := i) (gs := gs) (k := k)
    (t := t) (d := e.target) (p.permit more hold)
  refine authorizedStep step auth (fun _ => Piece.valid_single.mp)
    (Indexed.localChange keep stable) _ ?_
  refine Complete.trans (BI.sep_mono_right
    (Complete.trans BI.wand_elim_right (BI.pure_imp_elim typed)))
    (go f t k gs ready roots types E Φ ?_)
  intro r u trace active retained ptr
  exact kont r u (.cons step auth trace) (active.trans (Radium.Heap.close_congr stable _)) retained ptr

theorem store {dst : Index} {value : Scalar} {v : Int}
    (p : Instruction loans i c ps (.storeIndex dst value e) es qs)
    (valid : 0 ≤ dst.index.eval s ∧ dst.index.eval s < dst.length.eval s)
    (fits : dst.element.lo ≤ value.eval s ∧ value.eval s ≤ dst.element.hi)
    (after : Continues loans i qs e bases s P K) :
    Executes loans i c ps bases s
      (cells bases dst.slot (dst.index.eval s) v ∗ₙ
        (cells bases dst.slot (dst.index.eval s) (value.eval s) -∗ₙ P)) K := by
  intro f h k gs hold roots types start stack E Φ kont
  obtain ⟨used,slot,source,same⟩ := p.checked
  obtain ⟨x,hx,ty⟩ := root (src := dst) types slot
  have loc := Indexed.resolve (src := dst) hold used (by rw [roots,hx]) ty valid
  have read := hold.known.eval (e := value) (fun j hj => source j hj)
  simp only [cells,hx]
  refine BI.pure_elim _ (access _) ?_
  rintro ⟨live,_,free⟩
  rw [← ty] at fits
  obtain ⟨t,written,fresh,stored,kept,shape⟩ := Memory.store live fits
  have stable := Memory.shape_active shape
  have ready := Indexed.unchanged hold free.2 kept same
  obtain ⟨_,more,go⟩ := after
  have step : Step ⟨running i c f k,h⟩ (es ++ e.events) ⟨running i e.target f k,t⟩ :=
    p.actual hold (by simp [Semantics.advance,loc,read,written,running,follow])
  have auth := Authorized.localStep (i := i) (gs := gs) (k := k)
    (t := t) (d := e.target) (p.permit more hold)
  rw [group]
  have pin : ∀ w, Piece.Valid w (Indexed.withCell f h (elementAt x (dst.index.eval s)) v) → w = h :=
    fun _ ok => Piece.valid_single.mp (Piece.valid_join.mp ok).1
  refine authorizedStep step auth pin
    (Indexed.writeChange free fresh stored kept stable) _ ?_
  rw [← group]
  refine Complete.trans (BI.sep_mono_right BI.wand_elim_right)
    (go f t k gs ready roots types E Φ ?_)
  intro r u trace active retained ptr
  exact kont r u (.cons step auth trace) (active.trans (Radium.Heap.close_congr stable _)) retained ptr

end Executes

run_meta Alaya.Language.audit [``Executes.advance, ``Executes.ret, ``Executes.load, ``Executes.store]

end Svr.Logic.Spatial
