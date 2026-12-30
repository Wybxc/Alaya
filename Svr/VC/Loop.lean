import Svr.VC.Rules

/-! Retie a genuine control-flow back edge by well-founded induction.
The body is checked under an abstract successor condition and its proof.
At a recursive use the postcondition is unchanged, the invariant holds
and the variant is strictly smaller. A proposed annotation alone proves
none of these obligations. -/
namespace Svr.VC
open Svr.Rust Svr.Semantics Svr.Logic Svr.Spec Svr.Link

abbrev Invariant := Option Spatial.Checkpoint

namespace Invariant

def Fits (u : Source) (site : Site) : Invariant → Prop
  | none => True
  | some p => p.Fits u.body site.control

instance (u site inv) : Decidable (Fits u site inv) := by
  cases inv <;> unfold Fits <;> infer_instance

def facts (s : Values) : Invariant → Prop
  | none => True
  | some p => p.formula.holds s

def input (s : Values) : Invariant → LocalAssertion
  | none => privateFrame
  | some p => p.input s

variable {u : Source} {site : Site} {i : Image} {s : Values} {K : Values → Prop}
  {view : Invariant}

theorem close (fit : Fits u site view) (same : i.body = u.body) (ok : facts s view)
    (next : StmtWP u.loans i site.control site.live s K i.reserve (input s view)) :
    StmtWP u.loans i site.control site.live s K := by
  cases view with
  | none => exact next
  | some p => exact p.establish (same.symm ▸ fit) ok next

theorem expose (fit : Fits u site view) (same : i.body = u.body)
    (next : facts s view → StmtWP u.loans i site.control site.live s K) :
    StmtWP u.loans i site.control site.live s K i.reserve (input s view) := by
  cases view with
  | none => exact next trivial
  | some p => exact p.use (same.symm ▸ fit) next

end Invariant

def cycleCondition (view : Invariant) (inv : Values → Values → Prop) (variant : Values → Nat)
    (body : Condition → Condition) : Condition :=
  fun seed K => inv seed seed ∧ Invariant.facts seed view ∧
    ∀ s, inv seed s → Invariant.facts s view →
      body (fun t Q => Q = K ∧ inv seed t ∧ Invariant.facts t view ∧ variant t < variant s) s K

theorem Proves.loop (u : Source) (lib : Interface) (site : Site)
    (view : Invariant) (fit : Invariant.Fits u site view)
    (inv : Values → Values → Prop) (variant : Values → Nat)
    (body : Condition → Condition)
    (step : ∀ next, Proves u lib site next → Proves u lib site (body next)) :
    Proves u lib site (cycleCondition view inv variant body) := by
  rintro i code linked slots seed K ⟨init,first,preserve⟩
  suffices result : ∀ s, inv seed s → ∀ j : Image, j.body = u.body → Imports j lib →
      StmtWP u.loans j site.control site.live s K j.reserve (Invariant.input s view) from
    Invariant.close fit code first (result seed init i code linked)
  intro s
  induction s using (measure variant).wf.induction with
  | h s ih =>
    intro valid j current providers
    let back : Condition := fun t Q => Q = K ∧ inv seed t ∧ Invariant.facts t view ∧ variant t < variant s
    have smaller : Proves u lib site back := by
      rintro callee same imports _ t _ ⟨rfl,next,holds,lt⟩
      exact Invariant.close fit same holds (ih t lt next callee same imports)
    exact Invariant.expose fit current fun h =>
      step back smaller j current providers slots s K (preserve s valid h)

/-- The default automation keeps initialized word bounds, unchanged
observations and any explicit local claims at the header. Other clients
can instantiate `Proves.loop` with arbitrary predicates and measures. -/
structure LoopHint where
  bounds : List (Nat × ScalarType)
  fixed : List Nat
  claims : List Scalar
  limits : List (Nat × Scalar)
  rank : Scalar
  view : Invariant
  deriving Lean.ToExpr

namespace LoopHint

def bounded (s : Values) : List (Nat × ScalarType) → Prop
  | [] => True
  | (i,t) :: rest => t.lo ≤ s i ∧ s i ≤ t.hi ∧ bounded s rest

def stable (start s : Values) : List Nat → Prop
  | [] => True
  | i :: rest => s i = start i ∧ stable start s rest

def holds (s : Values) : List Scalar → Prop
  | [] => True
  | e :: rest => e.eval s = 1 ∧ holds s rest

/-- A newly established bound need not hold on entry. Keeping the
initial alternative also covers loops executing zero times. -/
def reached (start s : Values) : List (Nat × Scalar) → Prop
  | [] => True
  | (i,e) :: rest => (s i = start i ∨ e.eval s = 1) ∧ reached start s rest

def invariant (hint : LoopHint) (start s : Values) : Prop :=
  bounded s hint.bounds ∧ stable start s hint.fixed ∧ holds s hint.claims ∧
    reached start s hint.limits

def variant (hint : LoopHint) (s : Values) := (hint.rank.eval s).toNat

end LoopHint
end Svr.VC
