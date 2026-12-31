import Svr.VC.Procedure

/-! Spatial premises for the same inspected rows as the scalar automation.
They are ordinary BI assertions. A successor can be a proved suffix or
an obligation at a cut. No assertion is evaluated as Rust code. -/
namespace Svr.VC.Resource
open Svr.Semantics Svr.Rust Svr.Logic Svr.Logic.Spatial Svr.Spec LifetimeLogic Noel
open scoped Noel.Logic

abbrev Back (A : Type) := Site → Values → A
abbrev Demand := (A : Type) → BI A → Cells A → (Values → A) → Back A → Values → A

section
variable {A : Type} [b : BI A]

def require (φ : Prop) (P : A) := Alaya.BI.emptyFact b φ ∗ₙ P

def read (cell : Int → A) (ty : ScalarType) (next : Int → A) :=
  Alaya.BI.existsOf b fun v =>
    cell v ∗ₙ (cell v -∗ₙ (Connectives.pure (ty.lo ≤ v ∧ v ≤ ty.hi) →ₙ next v))

def write (cell : Int → A) (z : Int) (next : A) :=
  Alaya.BI.existsOf b fun v => cell v ∗ₙ (cell z -∗ₙ next)

/-- A local mathematical claim has to hold at this instruction's actual
snapshot. Peeling the resulting pure facts leaves the action unchanged. -/
def atPoint (s : Values) (next : A) : Steps → A
  | [] => next
  | .proved p .. :: more | .math _ (some p) :: more =>
    require (p.eval s = 1) (atPoint s next more)
  | _ :: more => atPoint s next more

theorem atPoint_next (s : Values) (next : A) (steps : Steps) :
    atPoint s next steps ⊢ₙ next := by
  induction steps with
  | nil => exact Alaya.BI.refl b _
  | cons step tail ih =>
    have skip (p : Scalar) : require (p.eval s = 1) (atPoint s next tail) ⊢ₙ next :=
      Alaya.BI.emptyElim b _ _ _ (fun _ => ih)
    cases step with
    | math _ cut => cases cut with
      | none => exact ih
      | some p => exact skip p
    | proved p _ _ _ _ => exact skip p
    | _ => exact ih

def first : List (Values → A) → Values → A
  | [] => fun _ => Connectives.pure False
  | k :: _ => k

def select (key : Int) : List Int → List (Values → A) → Values → A
  | [], ds => first ds
  | _ :: _, [] => fun _ => Connectives.pure False
  | v :: vs, d :: ds => fun s => if key = v then d s else select key vs ds s

def action (mode : Correctness) (slots : List Procedure) (sig : Svr.Rust.Signature) (size : Nat) (cell : Cells A) (K : Values → A) (ds : List (Values → A)) (s : Values) :
    Action → A
  | .ret xs => require (Observed sig (values s xs)) (K (values s xs))
  | .fault => Connectives.pure False
  | .call k args d =>
    match slots[k]?, d.resume with
    | some p, .direct _ =>
      if Memory.Selects sig.slices d.bases p.signature.slices ∧ d.loans = [] ∧
          args.length = p.signature.inputs.length ∧ p.mode.covers mode then
        let input := values s args
        require (fits input 0 p.signature.inputs) <|
          invoke b p (projectCells b cell d.bases) input fun r =>
            first ds (resumed size s d p.signature.resultWidth (vector p.signature r))
      else Connectives.pure False
    | _, _ => Connectives.pure False
  | .jump _ | .clear .. => first ds s
  | .assign base ts rhs _ =>
    let r := values s (exactFields rhs)
    require (fits r 0 ts) (first ds (patch size s (List.range' base ts.length) r.data))
  | .guard test _ => require (test.eval s = 1) (first ds s)
  | .switch test cases _ => select (test.eval s) (cases.map Prod.fst) ds s
  | .loadIndex dst src _ =>
    let j := src.index.eval s
    require (0 ≤ j ∧ j < src.length.eval s) <|
      read (cell src.slot j) src.element fun v =>
        first ds (patch size s (List.range' dst 1) [v])
  | .storeIndex dst value _ =>
    let j := dst.index.eval s
    let z := value.eval s
    require (0 ≤ j ∧ j < dst.length.eval s) <|
      require (dst.element.lo ≤ z ∧ z ≤ dst.element.hi) <|
        write (cell dst.slot j) z (first ds s)

end

def condition (mode : Correctness) (slots : List Procedure) (sig : Svr.Rust.Signature) (size : Nat)
    (a : Action) (ds : List Demand) (steps : Steps) : Demand :=
  fun A b cell K back s =>
    letI := b
    atPoint s (action mode slots sig size cell K (ds.map (fun d => d A b cell K back)) s a) steps

def cut (site : Site) : Demand := fun _ _ _ _ back => back site

def At [Model] (scope : Scope) (u : OpenSource) (i : Image) (xs : Fields) (K : Values → SpatialProp)
    (site : Site) (need : Values → SpatialProp) : Prop :=
  ∀ s, Executes u.loans i site.control site.live xs s (need s) K scope

/-- A checked row has to take a step before it can use a cut. Only
a successor can transfer control directly to a cut. -/
def Derives (depth : Scope → Scope) (u : OpenSource) (site : Site) (d : Demand) : Prop :=
  ∀ i : Image, i.body = u.body → Link.Supplied Implements i u.slots →
    ∀ [_m : Model] (xs : Fields) K (back : Back SpatialProp) (scope : Scope),
    scope ≤ .full u.mode → (∀ target, At (depth scope) u i xs K target (back target)) →
    At scope u i xs K site (d SpatialProp inferInstance (cells xs) K back)

abbrev Proves := Derives Scope.prior
abbrev Successor := Derives id

theorem Proves.cut (u : OpenSource) (site : Site) : Successor u site (Resource.cut site) :=
  fun _ _ _ [_] _ _ _ _ _ ih => ih site

theorem Proves.next {u site d} (proof : Proves u site d) : Successor u site d :=
  fun i code bound [_] xs K back scope ok ih => proof i code bound xs K back scope ok
    fun target s => (ih target s).restrict scope.earlier

inductive Successors (u : OpenSource) (ps : Permissions) : List Edge → List Demand → Prop where
  | nil : Successors u ps [] []
  | cons {e es next d ds} :
      arrive u.loans ps e = .ok next → Successor u next d → Successors u ps es ds →
      Successors u ps (e :: es) (d :: ds)

section
variable [m : Model] {scope : Scope} {loans : Schedule} {i : Image} {c : Control} {ps qs : Permissions}
  {s : Values} {xs : Fields} {P : SpatialProp} {K : Values → SpatialProp}
  {ds : List (Values → SpatialProp)}

theorem learn {φ : Prop} (run : φ → Executes loans i c ps xs s P K scope) :
    Executes loans i c ps xs s (require φ P) K scope := by
  intro f h k gs hold roots types room limit saved stack extra start accounts E Φ stage member kont
  refine Complete.trans (BI.sep_mono_right BI.sep_assoc.mp) (Complete.trans BI.sep_left_comm.mp ?_)
  exact Alaya.BI.emptyElim inferInstance φ _ _ fun fact =>
    run fact f h k gs hold roots types room limit saved stack extra E Φ stage member kont

theorem choose {X : Type} {F : X → SpatialProp}
    (run : ∀ v, Executes loans i c ps xs s (F v) K scope) :
    Executes loans i c ps xs s (Alaya.BI.existsOf inferInstance F) K scope := by
  intro f h k gs hold roots types room limit saved stack extra start accounts E Φ stage member kont
  refine Complete.trans (BI.sep_mono_right BI.sep_exists_right.mp) ?_
  exact Complete.trans BI.sep_exists_left.mp (BI.exists_elim fun v =>
    run v f h k gs hold roots types room limit saved stack extra E Φ stage member kont)

theorem impossible : Executes loans i c ps xs s (Connectives.pure False) K scope := by
  intro f h k gs hold roots types room limit saved stack extra start accounts E Φ stage member kont
  exact BI.pure_elim False (Complete.trans
    (BI.sep_mono BIAffine.drop (Complete.trans (BI.sep_mono_right BIAffine.drop) BI.sep_emp.mp))
    BI.emp_sep.mp)
    False.elim

inductive Paths (scope : Scope) (loans : Schedule) (i : Image) (ps : Permissions) (xs : Fields)
    (K : Values → SpatialProp) : List Edge → List (Values → SpatialProp) → Prop where
  | nil : Paths scope loans i ps xs K [] []
  | cons {e es d ds} :
      (∀ s, Continues loans i ps e xs s (d s) K scope) →
      Paths scope loans i ps xs K es ds → Paths scope loans i ps xs K (e :: es) (d :: ds)

theorem paths {u : OpenSource} {es alternatives}
    (ready : Successors u ps es alternatives) (code : i.body = u.body)
    (bound : Link.Supplied Implements i u.slots) {back : Back SpatialProp} (le : scope ≤ Scope.full u.mode)
    (ih : ∀ site, At scope.prior u i xs K site (back site)) :
    Paths scope u.loans i ps xs K es
      (alternatives.map (fun d => d SpatialProp inferInstance (cells xs) K back)) := by
  induction ready with
  | nil => exact .nil
  | cons arrival proof _ tail =>
    obtain ⟨equal,perm⟩ := arrive_sound arrival
    refine .cons (fun s => ⟨_,perm,?_⟩) tail
    rw [equal]
    exact proof i code bound xs K back scope.prior (Scope.trans scope.earlier le) ih s

private theorem direct {e : Edge} (r : Paths scope loans i ps xs K [e] ds) (s : Values) :
    Continues loans i ps e xs s (first ds s) K scope := by
  cases r with
  | cons go _ => exact go s

private theorem selected {key : Int} {cases : List (Int × Edge)} {other : Edge}
    (ready : Paths scope loans i ps xs K (cases.map Prod.snd ++ [other]) ds) :
    ∃ e, Semantics.select key cases (some other) = some e ∧
      Continues loans i ps e xs s (select key (cases.map Prod.fst) ds s) K scope := by
  induction cases generalizing ds with
  | nil => exact ⟨other,rfl,direct ready s⟩
  | cons pair cases ih =>
    rcases pair with ⟨v,e⟩
    cases ready with
    | cons go rest =>
      by_cases equal : key = v
      · exact ⟨e,by simp [Semantics.select,equal],by simpa [select,equal] using go s⟩
      · obtain ⟨next,chosen,after⟩ := ih rest
        exact ⟨next,by simpa [Semantics.select,equal] using chosen,by simpa [select,equal] using after⟩

theorem sound {mode : Correctness} (le : scope ≤ .full mode) {es a} {slots : List Procedure} (bound : Link.Supplied Implements i slots)
    (typed : i.body.imports = slots.map Procedure.signature) (p : Instruction loans i c ps a es qs) (exit : exitOK i.body qs a)
    (ready : Paths scope loans i qs xs K (edges a) ds) :
    Executes loans i c ps xs s (action mode slots i.body.cfg.signature i.body.fields.length (cells xs) K ds s a) K scope := by
  cases a with
  | fault => exact impossible
  | call k args d =>
    rw [action]
    cases atSlot : slots[k]? with
    | none => exact impossible
    | some slot =>
      cases route : d.resume with
      | pointer => exact impossible
      | direct e =>
        obtain ⟨callee,target,capacity,same,checked⟩ := bound k slot atSlot
        have sig : i.body.imports[k]? = some callee.body.cfg.signature := by
          rw [typed,List.getElem?_map,atSlot,same]; rfl
        simp only [← same]
        split
        · rename_i ok
          rw [edges,route] at ready
          refine learn fun valid => ?_
          unfold invoke pending
          simp only [← same]
          refine choose fun g => Executes.call (api := slot.family g SpatialProp inferInstance)
            p target capacity sig ok.1 ok.2.1 valid ?_ (checked g) (Scope.trans le (Scope.covers ok.2.2.2)) ?_
          · simpa [values,ofFields] using ok.2.2.1
          · intro r obs
            refine ⟨e,by rw [route]; rfl,?_⟩
            rw [vector_eq obs]
            exact direct ready _
        · exact impossible
  | ret => exact learn (Executes.ret p exit)
  | jump =>
    exact Executes.advance p (fun _ h _ hold =>
      ⟨h,rfl,hold.same p.checked,Memory.Keeps.refl _ _,rfl⟩) (direct ready s)
  | clear => exact Executes.advance p p.moveClear (direct ready s)
  | assign => exact learn fun valid => Executes.advance p (p.moveAssign valid) (direct ready _)
  | guard => exact learn fun valid => Executes.advance p (p.moveGuard valid) (direct ready _)
  | switch test cases other =>
    obtain ⟨_,choice,after⟩ := selected (cases := cases) (key := test.eval s)
      (s := s) (other := other) ready
    exact Executes.advance p (p.moveSwitch choice) after
  | loadIndex =>
    exact learn fun valid => choose fun v => Executes.load (v := v) p valid fun _ => direct ready _
  | storeIndex =>
    exact learn fun valid => learn fun fits => choose fun v =>
      Executes.store (v := v) p valid fits (direct ready s)

end

theorem Proves.row (u : OpenSource) (site : Site) (row : Inspection) (ds : List Demand)
    (check : inspect u.toSource site = .ok row)
    (successors : Successors u row.after (edges row.action) ds) :
    Proves u site (condition u.mode u.slots u.body.cfg.signature u.body.fields.length row.action ds row.marks.steps) := by
  intro i code bound m xs K back scope le ih s
  have p := inspect_sound check
  have run := sound (s := s) le bound (by rw [code]; exact u.typed) (p.instruction i code) (by rw [code]; exact p.returned)
    (paths successors code bound le ih)
  unfold condition
  rw [← code]
  exact Executes.strengthen (atPoint_next s _ row.marks.steps) run

run_meta Alaya.Language.audit [``Proves.row, ``sound]

end Svr.VC.Resource
