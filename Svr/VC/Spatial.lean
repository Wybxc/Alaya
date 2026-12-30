import Svr.VC.Inspect
import Svr.Logic.Program.Invoke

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

def first : List (Values → A) → Values → A
  | [] => fun _ => Connectives.pure False
  | k :: _ => k

def select (key : Int) : List Int → List (Values → A) → Values → A
  | [], ds => first ds
  | _ :: _, [] => fun _ => Connectives.pure False
  | v :: vs, d :: ds => fun s => if key = v then d s else select key vs ds s

def action (sig : Svr.Rust.Signature) (size : Nat) (cell : Cells A) (K : Values → A) (ds : List (Values → A)) (s : Values) :
    Action → A
  | .ret xs => require (Observed sig (values s xs)) (K (values s xs))
  | .fault | .call .. => Connectives.pure False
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

def condition (sig : Svr.Rust.Signature) (size : Nat) (a : Action) (ds : List Demand) : Demand :=
  fun A b cell K back s =>
    letI := b
    action sig size cell K (ds.map (fun d => d A b cell K back)) s a

def cut (site : Site) : Demand := fun _ _ _ _ back => back site

def At [Model] (u : Source) (i : Image) (xs : Fields) (K : Values → SpatialProp)
    (site : Site) (need : Values → SpatialProp) : Prop :=
  ∀ s, Executes u.loans i site.control site.live xs s (need s) K

def Proves (u : Source) (site : Site) (d : Demand) : Prop :=
  ∀ i : Image, i.body = u.body → ∀ [_m : Model] (xs : Fields) K (back : Back SpatialProp),
    (∀ target, At u i xs K target (back target)) →
    At u i xs K site (d SpatialProp inferInstance (cells xs) K back)

theorem Proves.cut (u : Source) (site : Site) : Proves u site (Resource.cut site) :=
  fun _ _ [_] _ _ _ ih => ih site

inductive Successors (u : Source) (ps : Permissions) : List Edge → List Demand → Prop where
  | nil : Successors u ps [] []
  | cons {e es next d ds} :
      arrive u.loans ps e = .ok next → Proves u next d → Successors u ps es ds →
      Successors u ps (e :: es) (d :: ds)

section
variable [m : Model] {loans : Schedule} {i : Image} {c : Control} {ps qs : Permissions}
  {s : Values} {xs : Fields} {P : SpatialProp} {K : Values → SpatialProp}
  {ds : List (Values → SpatialProp)}

theorem learn {φ : Prop} (run : φ → Executes loans i c ps xs s P K) :
    Executes loans i c ps xs s (require φ P) K := by
  intro f h k gs hold roots types room limit saved stack extra start accounts E Φ kont
  refine Complete.trans (BI.sep_mono_right BI.sep_assoc.mp) (Complete.trans BI.sep_left_comm.mp ?_)
  exact Alaya.BI.emptyElim inferInstance φ _ _ fun fact =>
    run fact f h k gs hold roots types room limit saved stack extra E Φ kont

theorem choose {X : Type} {F : X → SpatialProp}
    (run : ∀ v, Executes loans i c ps xs s (F v) K) :
    Executes loans i c ps xs s (Alaya.BI.existsOf inferInstance F) K := by
  intro f h k gs hold roots types room limit saved stack extra start accounts E Φ kont
  refine Complete.trans (BI.sep_mono_right BI.sep_exists_right.mp) ?_
  exact Complete.trans BI.sep_exists_left.mp (BI.exists_elim fun v =>
    run v f h k gs hold roots types room limit saved stack extra E Φ kont)

theorem impossible : Executes loans i c ps xs s (Connectives.pure False) K := by
  intro f h k gs hold roots types room limit saved stack extra start accounts E Φ kont
  exact BI.pure_elim False (Complete.trans
    (BI.sep_mono BIAffine.drop (Complete.trans (BI.sep_mono_right BIAffine.drop) BI.sep_emp.mp))
    BI.emp_sep.mp)
    False.elim

inductive Paths (loans : Schedule) (i : Image) (ps : Permissions) (xs : Fields)
    (K : Values → SpatialProp) : List Edge → List (Values → SpatialProp) → Prop where
  | nil : Paths loans i ps xs K [] []
  | cons {e es d ds} :
      (∀ s, Continues loans i ps e xs s (d s) K) →
      Paths loans i ps xs K es ds → Paths loans i ps xs K (e :: es) (d :: ds)

theorem paths {u : Source} {es alternatives}
    (ready : Successors u ps es alternatives) (code : i.body = u.body)
    {back : Back SpatialProp} (ih : ∀ site, At u i xs K site (back site)) :
    Paths u.loans i ps xs K es
      (alternatives.map (fun d => d SpatialProp inferInstance (cells xs) K back)) := by
  induction ready with
  | nil => exact .nil
  | cons arrival proof _ tail =>
    obtain ⟨equal,perm⟩ := arrive_sound arrival
    refine .cons (fun s => ⟨_,perm,?_⟩) tail
    rw [equal]
    exact proof i code xs K back ih s

private theorem direct {e : Edge} (r : Paths loans i ps xs K [e] ds) (s : Values) :
    Continues loans i ps e xs s (first ds s) K := by
  cases r with
  | cons go _ => exact go s

private theorem selected {key : Int} {cases : List (Int × Edge)} {other : Edge}
    (ready : Paths loans i ps xs K (cases.map Prod.snd ++ [other]) ds) :
    ∃ e, Semantics.select key cases (some other) = some e ∧
      Continues loans i ps e xs s (select key (cases.map Prod.fst) ds s) K := by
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

theorem sound {es a} (p : Instruction loans i c ps a es qs) (exit : exitOK i.body qs a)
    (ready : Paths loans i qs xs K (edges a) ds) :
    Executes loans i c ps xs s (action i.body.cfg.signature i.body.fields.length (cells xs) K ds s a) K := by
  cases a with
  | fault | call => exact impossible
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

theorem Proves.row (u : Source) (site : Site) (row : Inspection) (ds : List Demand)
    (check : inspect u site = .ok row)
    (successors : Successors u row.after (edges row.action) ds) :
    Proves u site (condition u.body.cfg.signature u.body.fields.length row.action ds) := by
  intro i code m xs K back ih s
  have p := inspect_sound check
  have run := sound (s := s) (p.instruction i code) (by rw [code]; exact p.returned)
    (paths successors code ih)
  unfold condition
  rw [← code]
  exact run

run_meta Alaya.Language.audit [``Proves.row, ``sound]

end Svr.VC.Resource
