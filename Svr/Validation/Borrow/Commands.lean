import Svr.Validation.Resource.Effect
import Svr.Validation.Borrow.Selector

/-! The primitives available to the scoped client. A name identifies a
loan, but only the unique live top can use or return it. -/
namespace Svr.Borrow.Commands
open Svr.Validation.Resource
open Effect

def loadRun (γ : Name) : Machine Int :=
  fun s => (readCurrent s γ).map fun z => (z,s)

private theorem load_preserves (γ : Name) (s : State) (z : Int) (t : State)
    (h : loadRun γ s = .ok (z,t)) : Advances s t := by
  unfold loadRun at h
  cases e : readCurrent s γ <;> rw [e] at h <;> cases h
  exact .now

def load (γ : Name) := primitive (loadRun γ) (load_preserves γ)

theorem checks_load (γ : Name) (s : State) (K : Int → State → Prop) :
    checks (load γ) s K ↔ ∃ z, readCurrent s γ = .ok z ∧ K z s := by
  rw [load, checks_primitive]
  unfold loadRun
  cases readCurrent s γ <;> simp [Except.map, and_assoc]

/-- The auxiliary result projects metadata from the state *before*
the transition. It cannot change the permission or the output state. -/
def actionRun {A : Type} (γ : Name) (a : Action) (label : State → A) : Machine A :=
  fun s => (step s γ a).map fun t => (label s,t)

private theorem action_valid {A : Type} (γ : Name) (a : Action) (label : State → A)
    (s : State) (v : A) (t : State) (h : actionRun γ a label s = .ok (v,t)) : Advances s t := by
  unfold actionRun at h
  cases ok : step s γ a <;> rw [ok] at h <;> cases h
  exact .action .now γ a ok

private def action {A : Type} (γ : Name) (a : Action) (label : State → A) :=
  primitive (actionRun γ a label) (action_valid γ a label)

private theorem checks_action {A : Type} (γ : Name) (a : Action) (label : State → A)
    (s : State) (K : A → State → Prop) :
    checks (action γ a label) s K ↔ ∃ t, step s γ a = .ok t ∧ K (label s) t := by
  rw [action, checks_primitive]
  unfold actionRun
  cases step s γ a <;> simp [Except.map, and_assoc]

def perform (γ : Name) (a : Action) := action γ a (fun _ => ())
def child (s : State) := LifetimeLogic.Name.field s.region s.next
def reborrow (γ : Name) := action γ .reborrow child

theorem run_perform (γ : Name) (a : Action) (s : State) :
    (perform γ a).run s = (step s γ a).map (fun t => ((),t)) := rfl

theorem run_reborrow (γ : Name) (s : State) :
    (reborrow γ).run s = (step s γ .reborrow).map (fun t => (child s,t)) := rfl

theorem checks_perform (γ : Name) (a : Action) (s : State) (K : Unit → State → Prop) :
    checks (perform γ a) s K ↔ ∃ t, step s γ a = .ok t ∧ K () t :=
  checks_action γ a (fun _ => ()) s K

theorem checks_reborrow (γ : Name) (s : State) (K : Name → State → Prop) :
    checks (reborrow γ) s K ↔ ∃ t, step s γ .reborrow = .ok t ∧ K (child s) t :=
  checks_action γ .reborrow child s K

/-- The only way out is through release. A copied name can survive
as a ghost label, without any right to use it for a later write. -/
def scopedLoan {A : Type} (γ : Name) (body : Name → Effect A) : Effect A :=
  (reborrow γ).bind fun δ =>
  (body δ).bind fun v =>
  (perform δ .release).bind fun _ => Effect.pure v

theorem checks_scope {A : Type} (γ : Name) (body : Name → Effect A) (s : State)
    (K : A → State → Prop) :
    checks (scopedLoan γ body) s K ↔
      ∃ t, step s γ .reborrow = .ok t ∧
        checks (body (child s)) t fun v u =>
          ∃ w, step u (child s) .release = .ok w ∧ K v w := by
  simp only [scopedLoan, checks_bind, checks_reborrow, checks_perform, checks_pure]

def selectRun (run : Provider) (l : Layout) : Machine Unit :=
  fun s => (run l s).map fun t => ((),t)

def selector (spec : Svr.Spec.Contract Pair View) (k : Region) (p : Pair) :
    Svr.Spec.Contract State (Unit × State) where
  pre s := s = init k p ∧ spec.pre p
  post _ x := ∃ i, x.2 = loan k p i ∧ spec.post p (view x.2 i)

theorem implements {run : Provider} {spec : Svr.Spec.Contract Pair View} (h : Borrow.Provides run spec)
    (l : Layout) (k : Region) (p : Pair) :
    Effect.Provides (selectRun run l) (selector spec k p) := by
  rintro _ ⟨rfl,pre⟩
  obtain ⟨_,ok,_,i,rfl,post⟩ := (h l k p pre).sound
  exact ⟨(), _, by rw [selectRun, ok]; rfl, .project .now i rfl, i, rfl, post⟩

def select {run : Provider} {spec : Svr.Spec.Contract Pair View} (h : Borrow.Provides run spec)
    (l : Layout) (k : Region) (p : Pair) :=
  Effect.call _ _ (implements h l k p)

theorem checks_select {run : Provider} {spec : Svr.Spec.Contract Pair View} (h : Borrow.Provides run spec)
    (l : Layout) (k : Region) (p : Pair) (K : Unit → State → Prop) :
    checks (select h l k p) (init k p) K ↔
      spec.pre p ∧ ∀ i, spec.post p (view (loan k p i) i) → K () (loan k p i) := by
  rw [select, checks_call]
  refine ⟨fun h => ⟨h.1.2, fun i post => h.2 () _ ⟨i,rfl,post⟩⟩, ?_⟩
  rintro ⟨pre,cont⟩
  refine ⟨⟨rfl, pre⟩, ?_⟩
  rintro _ _ ⟨i,rfl,post⟩
  exact cont i post

run_meta Alaya.Language.audit [``checks_load, ``checks_perform, ``checks_reborrow, ``checks_scope,
  ``implements, ``checks_select]

end Svr.Borrow.Commands
