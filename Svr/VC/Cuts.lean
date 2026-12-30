import Svr.VC.Spatial

/-! A cut names a real control and permission state, an arbitrary ghost
type and an assertion over that state. Every continuation re-establishes
a matching assertion with a strictly smaller natural measure. The caller
and the postcondition stay fixed across the induction. -/
namespace Svr.VC.Resource
open Svr.Semantics Svr.Rust Svr.Logic Svr.Logic.Spatial Svr.Spec LifetimeLogic Noel
open scoped Noel.Logic

def bounded (ts : List ScalarType) (s : Values) : List Nat → Prop
  | [] => True
  | j :: js =>
    match ts[j]? with
    | none => False
    | some t => t.lo ≤ s j ∧ s j ≤ t.hi ∧ bounded ts s js

theorem observed {b : Body} {s : Values} {f : Frame} {h : Radium.Heap} {c : Control}
    (hold : Memory.Holds b f h c s) :
    bounded b.fields s c.storage.initialized := by
  suffices all : ∀ js, js ⊆ c.storage.initialized → bounded b.fields s js from all _ (by simp)
  intro js
  induction js with
  | nil => exact fun _ => trivial
  | cons j js ih =>
    intro sub
    obtain ⟨x,hx,read⟩ := hold.known.field (sub (by simp : j ∈ j :: js))
    have ty : b.fields[j]? = some x.type := by rw [← hold.types,List.getElem?_map,hx]; rfl
    have ok := Indexed.bounds read
    rw [bounded,ty]
    exact ⟨ok.1,ok.2,ih (fun _ mem => sub (List.mem_cons_of_mem _ mem))⟩

structure Cut (u : OpenSource) (A : Type) where
  site : Site
  Ghost : Type
  stable : Values → Prop
  assertion : Values → Ghost → A
  measure : Values → Ghost → Nat
  body : Demand
  checked : Proves u site body

variable {u : OpenSource}

section
variable {A : Type} [b : BI A]

def Cut.enter (c : Cut u A) (fuel : Option Nat) (s : Values) :=
  require (c.stable s) <| Alaya.BI.existsOf b fun g => match fuel with
    | none => c.assertion s g
    | some n => require (c.measure s g < n) (c.assertion s g)

def resume (cuts : List (Cut u A)) (fuel : Option Nat) : Back A :=
  fun target s => match cuts.find? (fun c => c.site == target) with
    | none => Connectives.pure False
    | some c => c.enter fuel s

def Cut.Preserves (c : Cut u A) (cell : Cells A) (K : Values → A) (cuts : List (Cut u A)) :=
  ∀ s g, bounded u.body.fields s c.site.control.storage.initialized → c.stable s →
    c.assertion s g ⊢ₙ c.body A b cell K (resume cuts (some (c.measure s g))) s

def All (P : Cut u A → Prop) : List (Cut u A) → Prop
  | [] => True
  | c :: cs => P c ∧ All P cs

omit b in
theorem All.get {P : Cut u A → Prop} {cuts : List (Cut u A)} {c : Cut u A}
    (all : All P cuts) (mem : c ∈ cuts) : P c := by
  induction cuts with
  | nil => contradiction
  | cons d cs ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact all.1
    · exact ih all.2 m
end

theorem induction [m : Model] {i : Image} (code : i.body = u.body)
    (bound : Link.Supplied Implements i u.slots) {xs : Fields} {K : Values → SpatialProp} {cuts : List (Cut u SpatialProp)}
    (steps : All (fun c => c.Preserves (cells xs) K cuts) cuts) :
    ∀ site, At u i xs K site (resume cuts none site) := by
  let works (fuel : Option Nat) := ∀ site, At u i xs K site (resume cuts fuel site)
  have enter (fuel : Option Nat) (ih : ∀ n, (∀ k ∈ fuel, n < k) → works (some n)) :
      works fuel := by
    intro site s
    unfold resume
    cases found : cuts.find? (fun c => c.site == site) with
    | none => exact impossible
    | some c =>
      have same := List.find?_some found
      obtain rfl : c.site = site := beq_iff_eq.mp same
      refine learn fun stable => ?_
      have valid := All.get steps (List.mem_of_find?_eq_some found)
      have go (g : c.Ghost) (lt : ∀ k ∈ fuel, c.measure s g < k) :
          Executes u.loans i c.site.control c.site.live xs s (c.assertion s g) K := by
        intro f h k gs hold roots types room limit saved guards frame start stack E Φ kont
        have typed := observed hold
        rw [code] at typed
        exact Complete.trans (BI.sep_mono_right (BI.sep_mono_left (valid s g typed stable)))
          (c.checked i code bound xs K _ (ih _ lt) s f h k gs hold roots types room limit saved guards frame E Φ kont)
      refine choose fun g => ?_
      cases fuel with
      | none => exact go g (by simp)
      | some n => exact learn fun lt => go g (by simpa using lt)
  apply enter none
  intro n top
  clear top
  induction n using Nat.strongRecOn with
  | ind n smaller => exact enter (some n) fun j lt => smaller j (lt n rfl)

structure Derivation (u : OpenSource) where
  start : Demand
  plan : Proves u (entry u.body) start
  cuts : (A : Type) → BI A → Cells A → Values → List (Cut u A)

def Obligations (p : Derivation u) (api : Contract) : Prop :=
  ∀ (A : Type) (b : BI A) (cell : Cells A) (seed : Values),
    letI := b
    let cs := p.cuts A b cell seed
    let K := (api A b).post cell seed
    fits seed 0 u.body.cfg.signature.inputs →
      ((api A b).pre cell seed ⊢ₙ
        p.start A b cell K (resume cs none) (gather seed u.body.cfg.signature.order)) ∧
      All (fun c => c.Preserves cell K cs) cs

/-- The conclusion is the general program judgment for the supplied
implementation. The proof contains no shape assumption on the user's BI. -/
def Correct (body : Body) (slots : List Procedure) (api : Contract) : Prop :=
  ∀ i : Image, i.body = body → Link.Supplied Implements i slots →
    ∀ [_m : Model], Conditions.Checked i (api SpatialProp inferInstance)

theorem certify (u : OpenSource) (p : Derivation u) (api : Contract)
    (checked : u.toSource.validate = .ok ())
    (initial : replay [] (acquire u.body) = .ok (roots u.body))
    (proof : Obligations p api) : Correct u.body u.slots api := by
  intro i code bound m
  refine ⟨by rw [code]; exact Source.checkedLayout checked,
    u.loans,by rw [code]; exact Source.checkedSchedule checked,
    by rw [code]; exact replay_sound initial,?_⟩
  intro a accepted
  rw [code] at accepted
  dsimp only
  rw [code]
  obtain ⟨beginExec,steps⟩ := proof SpatialProp inferInstance
    (cells (Conditions.bases u.body.cfg.signature a)) a.input accepted.1
  exact Executes.strengthen beginExec (p.plan i code bound _ _ _ (induction code bound steps) _)

theorem Correct.satisfies {body : Body} {slots} {api : Contract} (proof : Correct body slots api)
    (i : Image) (code : i.body = body) (bound : Link.Supplied Implements i slots)
    [m : Model] (n : Nat) (space : i.cost ≤ n) :
    Satisfies i ((api SpatialProp inferInstance).spec body.cfg.signature n) := by
  rw [← code]
  exact (proof i code bound).satisfies space

run_meta Alaya.Language.audit [``certify, ``induction, ``Correct.satisfies]

end Svr.VC.Resource
