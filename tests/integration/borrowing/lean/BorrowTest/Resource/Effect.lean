import Svr.Logic.Symbolic.Interpretation
import BorrowTest.Borrow.Advance

/-! State in a logical block is a description. The permission to act
is supplied once, in the Noel assertion at the execution boundary.
The operational interpretation must follow the actual borrow protocol. -/
namespace BorrowTest.Resource
open Svr
open Svr.Logic Svr.Spec
open BorrowTest.Borrow
open scoped Noel.Logic

abbrev Machine (A : Type) := State → Except Fault (A × State)

structure Effect (A : Type) where
  run : Machine A
  logical : State → Block (A × State)
  adequate : ∀ s K, wp (logical s) K →
    ∃ v t, run s = .ok (v,t) ∧ Advances s t ∧ K (v,t)

namespace Effect
variable {A B : Type}

def semantics (c : Effect A) : Semantics State (A × State) where
  runs s r := c.run s = .ok r
  logical := c.logical
  advances s r := Advances s r.2
  deterministic _ _ _ first second := Except.ok.inj (first.symm.trans second)
  adequate s K h := by
    obtain ⟨v, t, ok, moved, post⟩ := c.adequate s K h
    exact ⟨(v,t), ok, moved, post⟩

def checks (c : Effect A) (s : State) (K : A → State → Prop) :=
  wp (c.logical s) (fun x => K x.1 x.2)

theorem sound {c : Effect A} {s : State} {K : A → State → Prop} (h : checks c s K) :
    ∃ v t, c.run s = .ok (v,t) ∧ Advances s t ∧ K v t :=
  by
    obtain ⟨⟨v, t⟩, ok, moved, post⟩ := c.semantics.adequate s (fun x => K x.1 x.2) h
    exact ⟨v, t, ok, moved, post⟩

def pure (x : A) : Effect A where
  run s := .ok (x,s)
  logical s := ret (x,s)
  adequate s _ h := ⟨x, s, rfl, .now, h⟩

def bind (c : Effect A) (k : A → Effect B) : Effect B where
  run s := c.run s >>= fun (x,t) => (k x).run t
  logical s := Svr.Logic.bind (c.logical s) fun (x,t) => (k x).logical t
  adequate s K h := by
    obtain ⟨v,t,ok,moved,next⟩ := c.adequate s _ ((wp_bind _ _ _).mp h)
    obtain ⟨w,u,done,more,post⟩ := (k v).adequate t K next
    exact ⟨w, u, by rw [ok]; exact done, moved.trans more, post⟩

theorem checks_bind (c : Effect A) (k : A → Effect B) (s : State) (K : B → State → Prop) :
    checks (bind c k) s K ↔ checks c s (fun v t => checks (k v) t K) :=
  wp_bind _ _ _

theorem checks_pure (x : A) (s : State) (K : A → State → Prop) :
    checks (pure x) s K ↔ K x s := Iff.rfl

/-- The assertion is erased from execution, and mandatory for verification. -/
def establish (p : Prop) : Effect Unit where
  run s := .ok ((),s)
  logical s := Svr.Logic.establish p (ret ((),s))
  adequate s _ h := ⟨(), s, rfl, .now, h.2 h.1⟩

theorem checks_assert (p : Prop) (s : State) (K : Unit → State → Prop) :
    checks (establish p) s K ↔ p ∧ (p → K () s) := Iff.rfl

/-- Both alternatives receive the same input *description*. Only the
selected branch executes. The continuation receives its resulting state. -/
def branch (p : Prop) [Decidable p] (yes no : Effect A) : Effect A where
  run s := if p then yes.run s else no.run s
  logical s := Svr.Logic.branch p (Decidable.em p) (yes.logical s) (no.logical s)
  adequate s K h := by
    split
    · rename_i pos; exact yes.adequate s K (h.1 pos)
    · rename_i neg; exact no.adequate s K (h.2 neg)

theorem checks_branch (p : Prop) [Decidable p] (yes no : Effect A) (s : State)
    (K : A → State → Prop) :
    checks (branch p yes no) s K ↔ (p → checks yes s K) ∧ (¬p → checks no s K) :=
  Iff.rfl

/-- The contract postcondition can hide all private choices. Its
implementation separately owes an actual, protocol-respecting result. -/
def Provides (run : Machine A) (spec : Contract State (A × State)) : Prop :=
  ∀ s, spec.pre s → ∃ v t, run s = .ok (v,t) ∧ Advances s t ∧ spec.post s (v,t)

theorem Provides.valid {run : Machine A} {spec : Contract State (A × State)}
    (h : Provides run spec) : spec.Valid := by
  intro s pre
  obtain ⟨v, t, _, _, post⟩ := h s pre
  exact ⟨(v,t), post⟩

def call (run : Machine A) (spec : Contract State (A × State))
    (provider : Provides run spec) : Effect A where
  run := run
  logical s := invoke spec provider.valid s ret
  adequate s K checked := by
    have h := (wp_call _ _ _ _).mp checked
    obtain ⟨v, t, ok, moved, post⟩ := provider s h.1
    exact ⟨v, t, ok, moved, h.2 _ post⟩

theorem checks_call (run : Machine A) (spec : Contract State (A × State))
    (h : Provides run spec) (s : State) (K : A → State → Prop) :
    checks (call run spec h) s K ↔ spec.pre s ∧ ∀ v t, spec.post s (v,t) → K v t := by
  unfold checks call
  simp only [wp_call, Contract.call, wp_return, Prod.forall]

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
