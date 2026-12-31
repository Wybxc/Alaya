import Svr.Logic.Program.Provides
import Svr.Logic.Typing.Function
import Svr.Logic.Program.View
import Svr.Logic.Program.Recursion

/-! Derive a typed function specification from a checked source contract.
The caller chooses the actual locations and the available stack capacity.
Returning a loan does not reconstruct the heap or discard allocation history. -/
namespace Svr.Logic.Spatial
open Svr.Semantics.Boundary
open Svr.Semantics (Image Fields Machine Radium.Heap)
open Svr.Spec
open Noel Ghost Jingle.Std Connectives MaskedUpdate
open scoped Noel.Logic
open Memory (Piece Room Ready Supplies Placed Intact External exterior)

def Accepts (api : PublicSpec) (a : Arguments) : Prop :=
  api.contract.pre a.input ∧ a.lent.map Svr.Semantics.Field.type = api.signature.ownedTypes ∧
    Placed api.signature.owners a.lent

def inputs (api : PublicSpec) (a : Arguments) := api.signature.tail.map a.input.get

def outputs (api : PublicSpec) (r : Values) := r.data.drop api.signature.resultWidth

/-- A record of the actual start, every authorized step and the final
physical footprint. The guard is used to specialize adequacy at a known
initial state. An ordinary caller only needs the space bound. -/
structure CallTrace (i : Image) (a : Arguments) (G : Svr.Semantics.Radium.Heap → Prop)
    (r : Output) : Prop where
  initial : LifetimeLogic.Trace [] (acquire i.body) (roots i.body)
  run : ∃ h loans m t, G h ∧ validateSchedule i.body loans = .ok () ∧
    Svr.Semantics.start i h a.lent a.input = some m ∧
    Audited m [⟨loans,roots i.body⟩] ⟨.returning r [],t⟩ [] ∧ Memory.Delivered i h a.lent r.observation t

variable [model : Model] {E : CoPset} {i : Image} {api : PublicSpec} {a : Arguments}
  {n : Nat} {G : Svr.Semantics.Radium.Heap → Prop}

def traced (i : Image) (api : PublicSpec) (n : Nat) (G : Svr.Semantics.Radium.Heap → Prop) :
    FunctionSpec where
  signature := api.signature
  pre a := Connectives.pure (Accepts api a) ∗ₙ
    Memory.owns resources (.bundle G a.lent (inputs api a))
  post a r := Connectives.pure (CallTrace i a G r ∧ api.contract.post a.input r.observation ∧
      Memory.ReturnsValue api.signature a.lent r) ∗ₙ
    Memory.owns resources (.bundle (Room · n) a.lent (outputs api r.observation))

/-- Ordinary clients need no particular heap history. Their precondition
uses just a capacity bound and ownership of the lent fields. -/
def typedSpec (api : PublicSpec) (n : Nat) : FunctionSpec where
  signature := api.signature
  pre a := Connectives.pure (Accepts api a) ∗ₙ
    space n ∗ₙ View.declared a.lent api.signature.tail a.input (inputs api a) api.before
  post a r := Connectives.pure (api.contract.post a.input r.observation ∧
      Memory.ReturnsValue api.signature a.lent r) ∗ₙ
    space n ∗ₙ View.declared a.lent (finalSlots api.signature)
      (observations api.signature a.input r.observation) (outputs api r.observation) api.after

private theorem finish {h t : Svr.Semantics.Radium.Heap} {r : Output}
    (room : Room h n) (sig : i.body.cfg.signature = api.signature)
    (result : Memory.Delivered i h a.lent r.observation t)
    (trace : CallTrace i a G r) (ptr : Memory.ReturnsValue i.body.cfg.signature a.lent r)
    (post : api.contract.post a.input r.observation) :
    Memory.owns resources (executing t (exterior h a.lent)) ⊢ₙ
      twp world E (.active (.returning r [])) ((traced i api n G).post a) := by
  have read : Svr.Semantics.loadFields t a.lent = some (outputs api r.observation) := by
    rw [outputs,← sig]; exact result.retained.contents
  refine twp_primitive world (· = t) rfl (fun env => current t env _) ?_ ?_
  · rintro _ rfl
    exact ⟨_,_,_,Physical.finish⟩
  · rintro _ rfl next env' forks move
    cases move with
    | compute step => cases step
    | finish =>
      refine ⟨r,rfl,rfl,?_⟩
      have good := (Piece.valid_bundle (P := (Room · n))).mpr ⟨room.restore result.restored,result.retained.ready,read⟩
      refine Complete.trans (Memory.update (Piece.update good Piece.client ?_))
        (Complete.trans (basic_to_shift (E := E)) ?_)
      · intro c ok allowed hc
        have ext := Piece.single_allows.mp allowed
        cases c with
        | authority => exact False.elim ok
        | stack => exact False.elim ext
        | asset x =>
          exact ⟨hc,(Piece.bundle_allows (Memory.traverse.mp read).1.symm).mpr ext.2⟩
      · exact MaskedUpdate.mono (BI.sep_mono_right (Complete.trans BI.emp_sep.mpr
          (BI.sep_mono_left (BI.pure_intro ⟨trace,post,sig ▸ ptr⟩))))

theorem tracedAt {mode : Correctness} (sig : i.body.cfg.signature = api.signature)
    (run : api.contract.pre a.input → Invoke i a.input (api.contract.post a.input) n (.full mode))
    (bound : ∀ h, G h → Room h n) :
    (traced i api n G).pre a ⊢ₙ programWP mode E (.call i a) ((traced i api n G).post a) := by
  refine BI.pure_elim (Accepts api a)
    (Complete.trans (BI.sep_mono_right BIAffine.drop) BI.sep_emp.mp) fun accepted => ?_
  refine Complete.trans (Complete.trans (BI.sep_mono_left BIAffine.drop) BI.emp_sep.mp) ?_
  let client := Piece.bundle G a.lent (inputs api a)
  change Memory.owns resources client ⊢ₙ _
  have invoke (h : Svr.Semantics.Radium.Heap) (ok : Piece.Valid h client) := by
    obtain ⟨guard,live,stored⟩ := Piece.valid_bundle.mp ok
    have supplies : Supplies api.signature h a.lent a.input :=
      ⟨live,accepted.2.1,stored,accepted.2.2⟩
    exact run accepted.1 h a.lent [] [] (exterior h a.lent)
      (by rw [sig]; exact supplies) (bound h guard)
      (fun _ ha => ha.1) (fun _ ha => ha.2)
  refine Stage.close fun stage atStage => ?_
  refine instruction (fun h => Piece.Valid h client) rfl (fun h => Memory.lookup h client) ?_ ?_
  · intro h ok
    obtain ⟨_,_,_,_,start,_⟩ := invoke h ok
    exact ⟨_,_,_,Physical.call start⟩
  · intro h ok next t forks move
    obtain ⟨guard,_,stored⟩ := Piece.valid_bundle.mp ok
    obtain ⟨loans,m,checked,initial,start,safe,rule⟩ := invoke h ok
    cases move with
    | call actual =>
      cases Option.some.inj (start.symm.trans actual)
      refine ⟨rfl,Complete.trans (enterStep (Piece.admits (Memory.traverse.mp stored).1.symm) safe)
        (Complete.trans (basic_to_shift (E := E)) (MaskedUpdate.mono (BI.sep_mono_right ?_)))⟩
      refine Stage.advance fun child earlier => ?_
      refine Complete.trans BI.emp_sep.mpr ?_
      refine before (Complete.trans (BI.sep_mono_left (acquireAccount initial loans []))
        (Complete.trans BasicUpdate.frame_right (BasicUpdate.mono BI.sep_symm))) ?_
      refine rule.prove E _ ((Scope.full mode).down atStage earlier) ?_
      rintro ⟨cfg,u⟩ gs ⟨r,eq,saved,result,ptr,post⟩ trace
      change cfg = _ at eq
      subst cfg gs
      have done : CallTrace i a G r := ⟨initial,h,loans,m,u,guard,checked,start,trace,result⟩
      rw [owns,ownedAccounts,BI.sep_emp.to_eq]
      exact Complete.trans (finish (bound h guard) sig result done ptr post) Stage.of_total

theorem verified (p : Provides i api) (budget : i.cost ≤ n)
    (bound : ∀ h, G h → Room h n) : Satisfies i (traced i api n G) api.mode :=
  ⟨p.signature,fun a _ => tracedAt p.signature (fun ok => (p.invoke a.input ok).weaken budget) bound⟩

private theorem input_fields (ok : Accepts api a) :
    View.declared a.lent api.signature.tail a.input (inputs api a) api.before =
      Memory.fields resources a.lent (inputs api a) :=
  View.declared_eq api.beforeFits (by simpa using congrArg List.length ok.2.1) ok.1.2.2 rfl

omit model in
private theorem final_values {r : Values} (ok : api.contract.post a.input r) :
    outputs api r = (finalSlots api.signature).map (observations api.signature a.input r).get := by
  have size : r.data.length = api.signature.resultWidth + api.signature.ownedTypes.length := by
    rw [ok.2.1]
    simp [Svr.Rust.Signature.outputs,Svr.Rust.Signature.resultWidth,
      Svr.Rust.Signature.ownedTypes,Svr.Rust.Signature.owners,Svr.Semantics.objectTypes,
      List.flatMap_map]
  apply List.ext_getElem
  · simp [outputs,finalSlots,size]
  intro j left right
  simp only [outputs,finalSlots,observations,List.getElem_drop,List.getElem_map,
    List.getElem_range',Nat.one_mul,get_snapshot]
  rw [ite_eq_right (by omega),show api.signature.inputs.length + api.signature.resultWidth + j -
    api.signature.inputs.length = api.signature.resultWidth + j by omega]
  simp only [outputs,List.length_drop] at left
  simp [Svr.Semantics.ofFields,Svr.Semantics.Values.get,List.getElem?_eq_getElem (show
    api.signature.resultWidth + j < r.data.length by omega)]

private theorem output_fields {r : Values} (ok : Accepts api a) (post : api.contract.post a.input r) :
    View.declared a.lent (finalSlots api.signature) (observations api.signature a.input r)
        (outputs api r) api.after = Memory.fields resources a.lent (outputs api r) :=
  View.declared_eq api.afterFits (by simpa using congrArg List.length ok.2.1)
    post.2.2.2 (final_values post)

/-- A recursive call can reserve an amount of stack that depends on
the input. The same reservation is returned, with the same addresses. -/
def typedBy (api : PublicSpec) (budget : Values → Nat) : FunctionSpec where
  signature := api.signature
  pre a := (typedSpec api (budget a.input)).pre a
  post a := (typedSpec api (budget a.input)).post a

theorem typedBy_rule {mode : Correctness} {budget : Values → Nat} (sig : i.body.cfg.signature = api.signature)
    (run : ∀ s, api.contract.pre s → Invoke i s (api.contract.post s) (budget s) (.full mode)) :
    Satisfies i (typedBy api budget) mode := by
  refine ⟨sig,?_⟩
  intro a E
  have call := tracedAt (api := api) (a := a) (E := E)
    (G := (Room · (budget a.input))) sig (run a.input) (fun _ h => h)
  simp only [typedBy,typedSpec,traced] at call ⊢
  refine BI.pure_elim (Accepts api a) Jingle.BI.sep_elim_left fun accepted => ?_
  rw [input_fields accepted]
  simp only [space,Memory.fields,Memory.owns_join]
  refine Complete.trans call (programWP.mono fun r => ?_)
  refine BI.pure_elim (api.contract.post a.input r.observation)
    (Complete.trans Jingle.BI.sep_elim_left (BI.pure_mono fun h => h.2.1)) fun post => ?_
  rw [output_fields accepted post]
  simp only [Memory.fields,Memory.owns_join]
  exact BI.sep_mono_left (BI.pure_mono And.right)

theorem typed (p : Provides i api) (budget : i.cost ≤ n) :
    Satisfies i (typedSpec api n) api.mode :=
  typedBy_rule (budget := fun _ => n) p.signature (fun s ok => (p.invoke s ok).weaken budget)

def SpatialTheorem (image : Image) (spec : PublicSpec) : Prop :=
  TypedFunction image spec.mode (fun [_] n => typedSpec spec n)

omit model in
theorem spatialTheorem (p : Provides i api) : SpatialTheorem i api :=
  fun [_] _ le => typed p le

theorem pureFrame (p : Provides i api) (pureABI : api.signature.roots = [])
    (x : Values) (input : api.contract.pre x) (F : SpatialProp) :
    space i.cost ∗ₙ F ⊢ₙ programWP api.mode E (.call i ⟨x,[]⟩) (fun r =>
      (Connectives.pure (api.contract.post x r.observation) ∗ₙ space i.cost) ∗ₙ F) := by
  have own : api.signature.owners = [] := by
    unfold Svr.Rust.Signature.owners
    rw [List.map_eq_nil_iff,List.filter_eq_nil_iff]
    intro ty mem loan
    obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp mem
    have idx : (ty,i) ∈ api.signature.parameters.zipIdx :=
      List.mem_iff_getElem?.mpr ⟨i,by simp [List.getElem?_zipIdx,atIndex]⟩
    have empty := (List.filterMap_eq_nil_iff.mp pureABI) (ty,i) idx
    simp [loan] at empty
  have accepts : Accepts api ⟨x,[]⟩ :=
    ⟨input,by simp [Svr.Rust.Signature.ownedTypes,own,Svr.Semantics.objectTypes],by rw [own]; exact .nil⟩
  have call := (typed p (Nat.le_refl _)).call ⟨x,[]⟩ E
  simp only [typedSpec] at call
  rw [input_fields accepts] at call
  simp only [(BI.pure_emp accepts).to_eq,BI.emp_sep.to_eq,inputs,
    Svr.Rust.Signature.tail,pureABI,List.flatMap_nil,List.map_nil,space,
    Memory.fields,Memory.owns_join,Piece.fields,Piece.join_unit] at call
  refine Complete.trans (BI.sep_mono_left (Complete.trans call (programWP.mono ?_))) (programWP.frame F)
  intro r
  exact BI.sep_mono (BI.pure_mono And.left) Jingle.BI.sep_elim_left

end Svr.Logic.Spatial
