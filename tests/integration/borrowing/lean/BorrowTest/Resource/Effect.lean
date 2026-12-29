import Svr.Spec.Contract
import BorrowTest.Borrow.Advance

/-! Each contract is justified by an actual protocol transition. The
spatial rule below supplies the unique authority for that transition. -/
namespace BorrowTest.Resource
open Svr.Spec
open BorrowTest.Borrow
open scoped Noel.Logic

abbrev Machine (A : Type) := State → Except Fault (A × State)

def Effect.Provides {A : Type} (run : Machine A) (spec : Contract State (A × State)) : Prop :=
  ∀ s, spec.pre s → ∃ v t, run s = .ok (v,t) ∧ Advances s t ∧ spec.post s (v,t)

structure Effect (A : Type) where
  run : Machine A
  spec : Contract State (A × State)
  provides : Effect.Provides run spec

namespace Effect
variable {A B : Type}

def checks (c : Effect A) (s : State) (K : A → State → Prop) :=
  c.spec.call s (fun r => K r.1 r.2)

theorem sound {c : Effect A} {s : State} {K : A → State → Prop} (h : checks c s K) :
    ∃ v t, c.run s = .ok (v,t) ∧ Advances s t ∧ K v t := by
  obtain ⟨v, t, ok, moved, post⟩ := c.provides s h.1
  exact ⟨v, t, ok, moved, h.2 (v,t) post⟩

def pure (x : A) : Effect A where
  run s := .ok (x,s)
  spec := ⟨fun _ => True, fun s r => r = (x,s)⟩
  provides s _ := ⟨x, s, rfl, .now, rfl⟩

private def continuation (k : A → Effect B) : Contract (A × State) (B × State) where
  pre r := (k r.1).spec.pre r.2
  post r := (k r.1).spec.post r.2

def bind (c : Effect A) (k : A → Effect B) : Effect B where
  run s := c.run s >>= fun (x,t) => (k x).run t
  spec := c.spec.andThen (continuation k)
  provides s h := by
    obtain ⟨v,t,ok,moved,post⟩ := c.provides s h.1
    obtain ⟨w,u,done,more,last⟩ := (k v).provides t (h.2 (v,t) post)
    refine ⟨w, u, ?_, moved.trans more, (v,t), post, last⟩
    dsimp only
    rw [ok]
    exact done

theorem checks_bind (c : Effect A) (k : A → Effect B) (s : State) (K : B → State → Prop) :
    checks (bind c k) s K ↔ checks c s (fun v t => checks (k v) t K) :=
  c.spec.call_andThen (continuation k) s (fun r => K r.1 r.2)

theorem checks_pure (x : A) (s : State) (K : A → State → Prop) :
    checks (pure x) s K ↔ K x s := by
  simp [checks, pure, Contract.call]

/-- The assertion is erased from execution and mandatory for verification. -/
def establish (p : Prop) : Effect Unit where
  run s := .ok ((),s)
  spec := ⟨fun _ => p, fun s r => p ∧ r = ((),s)⟩
  provides s hp := ⟨(), s, rfl, .now, hp, rfl⟩

theorem checks_assert (p : Prop) (s : State) (K : Unit → State → Prop) :
    checks (establish p) s K ↔ p ∧ (p → K () s) := by
  constructor
  · intro h
    exact ⟨h.1, fun hp => h.2 ((),s) ⟨hp, rfl⟩⟩
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    rintro _ ⟨_, rfl⟩
    exact h hp

def branch (p : Prop) [Decidable p] (yes no : Effect A) : Effect A :=
  if p then yes else no

theorem checks_branch (p : Prop) [Decidable p] (yes no : Effect A) (s : State)
    (K : A → State → Prop) :
    checks (branch p yes no) s K ↔ (p → checks yes s K) ∧ (¬p → checks no s K) := by
  by_cases h : p <;> simp [branch, h]

def call (run : Machine A) (spec : Contract State (A × State))
    (provider : Provides run spec) : Effect A :=
  ⟨run, spec, provider⟩

theorem checks_call (run : Machine A) (spec : Contract State (A × State))
    (h : Provides run spec) (s : State) (K : A → State → Prop) :
    checks (call run spec h) s K ↔ spec.pre s ∧ ∀ v t, spec.post s (v,t) → K v t := by
  simp only [checks, call, Contract.call, Prod.forall]

/-- An exact contract for a primitive operation. Faults fail the precondition. -/
def exactSpec (run : Machine A) : Contract State (A × State) where
  pre s := ∃ v t, run s = .ok (v,t)
  post s x := run s = .ok x

theorem primitive_provides (run : Machine A)
    (steps : ∀ s v t, run s = .ok (v,t) → Advances s t) :
    Provides run (exactSpec run) := by
  rintro s ⟨v,t,ok⟩
  exact ⟨v, t, ok, steps _ _ _ ok, ok⟩

def primitive (run : Machine A) (steps : ∀ s v t, run s = .ok (v,t) → Advances s t) :
    Effect A :=
  call run (exactSpec run) (primitive_provides run steps)

theorem checks_primitive (run : Machine A) (steps) (s : State) (K : A → State → Prop) :
    checks (primitive run steps) s K ↔ ∃ v t, run s = .ok (v,t) ∧ K v t := by
  unfold primitive
  rw [checks_call]
  constructor
  · rintro ⟨⟨v,t,ok⟩, next⟩
    exact ⟨v, t, ok, next _ _ ok⟩
  · rintro ⟨v,t,ok,post⟩
    refine ⟨⟨_, _, ok⟩, ?_⟩
    intro w u more
    cases Except.ok.inj (ok.symm.trans more)
    exact post

/-- The actual return value is part of the spatial postcondition.
The caller cannot supply a ghost value in its place. -/
def spatial (c : Effect A) (s : State) : Noel.Frame.Transformer (A × State) Authority.Spatial :=
  fun K => match c.run s with
    | .error _ => Noel.Connectives.pure False
    | .ok (x,t) => Authority.wp s (.ok t) fun u => K (x,u)

theorem strong (c : Effect A) (s : State) : Noel.Frame.Strong (spatial c s) := by
  intro K F
  unfold spatial
  cases c.run s with
  | error => exact fun _ ⟨_, _, _, h, _⟩ => False.elim h
  | ok result =>
    obtain ⟨x,t⟩ := result
    exact Authority.strong s (.ok t) (fun u => K (x,u)) F

def delivered (s : State) (K : A → State → Prop) (result : A × State) : Authority.Spatial :=
  Authority.post (fun t => Advances s t ∧ K result.1 t) result.2

/-- Thread a single owned state through the whole composition. A proof
of the pure condition cannot discharge the precondition of this entailment. -/
theorem frame {c : Effect A} {s : State} {K : A → State → Prop} (h : checks c s K)
    (F : Authority.Spatial) :
    Authority.own s ∗ₙ F ⊢ₙ spatial c s (fun x => delivered s K x ∗ₙ F) := by
  obtain ⟨v,t,ok,moved,post⟩ := sound h
  unfold spatial
  rw [ok]
  exact (Authority.Triple.intro (out := .ok t) (Q := fun u => Advances s u ∧ K v u)
    rfl moved.region ⟨moved, post⟩).frame F

theorem cannot_fail {c : Effect A} {s : State} {K : A → State → Prop} {f : Fault}
    (bad : c.run s = .error f) : ¬ checks c s K := by
  intro h
  obtain ⟨_,_,ok,_⟩ := sound h
  rw [bad] at ok
  contradiction

theorem cannot_duplicate {s t : State} (m : Advances s t) (r : Noel.Good Authority.Resource) :
    ¬ (Authority.own s ∗ₙ Authority.own t).holds r :=
  Authority.exclusive (congrArg LifetimeLogic.Region.allocation m.region) r

run_meta Alaya.Language.audit [``sound, ``checks_pure, ``checks_bind, ``checks_assert, ``checks_branch,
  ``checks_call, ``checks_primitive, ``strong, ``frame, ``cannot_fail, ``cannot_duplicate]

end Effect
end BorrowTest.Resource
