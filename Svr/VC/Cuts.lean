import Svr.VC.Spatial

/-! A cut names a real control and permission state, an arbitrary ghost
type and an assertion over that state. Every continuation re-establishes
a matching assertion. A measure adds a strict decrease condition. The caller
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
    have ok := TypedPlace.bounds read
    rw [bounded,ty]
    exact ⟨ok.1,ok.2,ih (fun _ mem => sub (List.mem_cons_of_mem _ mem))⟩

structure Cut (u : OpenSource) (A : Type) where
  site : Site
  Ghost : Type
  stable : Values → Prop
  assertion : Values → Ghost → A
  measure : Values → Ghost → Option Nat
  body : Demand
  checked : Proves u site body
  funded : u.restart.covers body.effect

variable {u : OpenSource}

section
variable {A : Type} [b : BI A]

def Cut.limit (c : Cut u A) (s : Values) (g : c.Ghost) :=
  if u.mode = .total then some ((c.measure s g).getD 0) else c.measure s g

def Cut.enter (c : Cut u A) (fuel : Option Nat) (s : Values) :=
  require (c.stable s) <| Alaya.BI.existsOf b fun g => match fuel with
    | none => c.assertion s g
    | some n => require ((c.measure s g).getD 0 < n) (c.assertion s g)

def resume (cuts : List (Cut u A)) (fuel : Option Nat) : Back A :=
  fun target s => match cuts.find? (fun c => c.site == target) with
    | none => Connectives.pure False
    | some c => c.enter fuel s

def Cut.Preserves (c : Cut u A) (cell : Cells A) (K : Values → A) (cuts : List (Cut u A)) :=
  ∀ s g, bounded u.body.fields s c.site.control.storage.initialized → c.stable s →
    c.assertion s g ⊢ₙ c.body.run A b cell K (resume cuts (c.limit s g)) s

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
    ∀ site, At (.full u.mode) u i xs K site (resume cuts none site) u.restart := by
  let works (C : Scope) (rank : Option Nat) :=
    ∀ site, At C u i xs K site (resume cuts rank site) u.restart
  have enter (C : Scope) (small : C ≤ .full u.mode) (rank : Option Nat)
      (ih : ∀ (c : Cut u SpatialProp) s g,
        (∀ k ∈ rank, (c.measure s g).getD 0 < k) → works C.prior (c.limit s g)) :
      works C rank := by
    intro site s
    unfold resume
    cases found : cuts.find? (fun c => c.site == site) with
    | none => exact impossible
    | some c =>
      have same := List.find?_some found
      obtain rfl : c.site = site := beq_iff_eq.mp same
      refine learn fun stable => ?_
      have valid := All.get steps (List.mem_of_find?_eq_some found)
      have go (g : c.Ghost) (lt : ∀ k ∈ rank, (c.measure s g).getD 0 < k) :
          Executes u.loans i c.site.control c.site.live xs s (c.assertion s g) K C u.restart := by
        intro f h k gs hold roots types room limit saved guards frame start stack E Φ stage ok kont
        have typed := observed hold
        rw [code] at typed
        exact Complete.trans (BI.sep_mono_right (BI.sep_mono_left (valid s g typed stable)))
          ((c.checked i code bound xs K _ C small (ih c s g lt) s).weaken c.funded
            f h k gs hold roots types room limit saved guards frame E Φ stage ok kont)
      refine choose fun g => ?_
      cases rank with
      | none => exact go g (by simp)
      | some n => exact learn fun lt => go g (by simpa using lt)
  cases mode : u.mode with
  | total =>
    have ranked (n : Nat) : ∀ C, C ≤ Scope.full u.mode → works C (some n) := by
      induction n using Nat.strongRecOn with
      | ind n smaller =>
        intro C le
        apply enter C le
        intro c s g lt
        rw [Cut.limit,ite_eq_left mode]
        exact smaller _ (lt n rfl) _ (Scope.trans C.earlier le)
    rw [← mode]
    apply enter _ (Scope.refl _) none
    intro c s g _
    rw [Cut.limit,ite_eq_left mode]
    exact ranked _ _ (Scope.full u.mode).earlier
  | «partial» =>
    suffices ok : ∀ rank, works (.full .partial) rank from ok none
    apply Scope.coinduct (fun C => ∀ rank, works C rank) (Scope.refl _)
    · intro C _ cover rank site s f h k gs hold roots types room limit saved guards frame start stack E Φ stage ok
      obtain ⟨D,mem,_,all⟩ := cover stage ok
      exact all rank site s f h k gs hold roots types room limit saved guards frame E Φ stage mem
    · intro C le ih rank
      exact enter C (by rw [mode]; exact le) rank fun _ _ _ _ => ih _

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
        p.start.run A b cell K (resume cs none) (gather seed u.body.cfg.signature.order)) ∧
      All (fun c => c.Preserves cell K cs) cs

/-- The conclusion is the general program judgment for the supplied
implementation. The proof contains no shape assumption on the user's BI. -/
def Correct (body : Body) (slots : List Procedure) (api : Contract) (mode : Correctness := .total)
    (effect : HeapEffect := .stable) : Prop :=
  ∀ i : Image, i.body = body → Link.Supplied Implements i slots →
    ∀ [_m : Model], Conditions.Checked i (api SpatialProp inferInstance) mode effect

theorem certify (u : OpenSource) (p : Derivation u) (api : Contract)
    (checked : u.toSource.validate = .ok ())
    (initial : replay [] (acquire u.body) = .ok (roots u.body))
    (proof : Obligations p api) : Correct u.body u.slots api u.mode
      (p.start.effect.external (objectCost u.body.cfg.objects)) := by
  intro i code bound m
  refine ⟨by rw [code]; exact Source.checkedLayout checked,
    u.loans,by rw [code]; exact Source.checkedSchedule checked,
    by rw [code]; exact replay_sound initial,p.start.effect,by rw [code]; exact HeapEffect.refl _,?_⟩
  intro a accepted
  rw [code] at accepted
  dsimp only
  rw [code]
  obtain ⟨beginExec,steps⟩ := proof SpatialProp inferInstance
    (cells (Conditions.bases u.body.cfg.signature a)) a.input accepted.1
  refine Executes.strengthen beginExec (p.plan i code bound _ _ _ _ (Scope.refl _) ?_ _)
  exact fun site s => (induction code bound steps site s).restrict (Scope.full u.mode).earlier

/-- Separate the stack-layout computation from potentially large dynamic
heap costs. Both normal forms have a checked equality witness. -/
theorem certifyBound (u : OpenSource) (p : Derivation u) (api : Contract)
    (stack : Nat) (effect : HeapEffect)
    (size : objectCost u.body.cfg.objects = stack)
    (budget : p.start.effect.external stack = effect)
    (checked : u.toSource.validate = .ok ())
    (initial : replay [] (acquire u.body) = .ok (roots u.body))
    (proof : Obligations p api) : Correct u.body u.slots api u.mode effect := by
  rw [← budget,← size]
  exact certify u p api checked initial proof

theorem Correct.satisfies {body : Body} {slots} {api : Contract} {mode : Correctness} {effect : HeapEffect}
    (proof : Correct body slots api mode effect)
    (i : Image) (code : i.body = body) (bound : Link.Supplied Implements i slots)
    [m : Model] (n : Nat) (space : i.cost ≤ n) :
    Satisfies i ((api SpatialProp inferInstance).spec body.cfg.signature n effect) mode := by
  rw [← code]
  exact (proof i code bound).satisfies space

run_meta Alaya.Language.audit [``certify, ``certifyBound, ``induction, ``Correct.satisfies]

end Svr.VC.Resource
