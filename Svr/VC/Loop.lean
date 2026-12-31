import Svr.VC.Rules

/-! Loop headers preserve the same invariant, frame and continuation in
both modes. A partial proof closes a guarded hypothesis by coinduction.
A total proof needs a strictly decreasing measure at every live back edge. -/
namespace Svr.VC
open Svr.Rust Svr.Semantics Svr.Logic Svr.Spec Svr.Link

open Spatial (Scope)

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
  {view : Invariant} {scope : Scope} {reserve : Nat}

theorem close (fit : Fits u site view) (same : i.body = u.body) (ok : facts s view)
    (next : StmtWP u.loans i site.control site.live s K reserve (input s view) scope) :
    StmtWP u.loans i site.control site.live s K reserve privateFrame scope := by
  cases view with
  | none => exact next
  | some p => exact p.establish (same.symm ▸ fit) ok next

theorem expose (fit : Fits u site view) (same : i.body = u.body)
    (next : facts s view → StmtWP u.loans i site.control site.live s K reserve privateFrame scope) :
    StmtWP u.loans i site.control site.live s K reserve (input s view) scope := by
  cases view with
  | none => exact next trivial
  | some p => exact p.use (same.symm ▸ fit) next

end Invariant

abbrev Variant := Option (Values → Nat)

/-- An explicitly supplied rank is checked in either mode. With no
rank, a total proof must exclude the back edge altogether. -/
def decreases (mode : Correctness) (variant : Variant) (t s : Values) :=
  match variant with
  | some rank => rank t < rank s
  | none => mode = Correctness.partial

def cycleCondition (mode : Correctness) (view : Invariant) (inv : Values → Values → Prop)
    (variant : Variant) (body : Condition → Condition) : Condition :=
  fun seed K => inv seed seed ∧ Invariant.facts seed view ∧
    ∀ s, inv seed s → Invariant.facts s view →
      body (fun t Q => Q = K ∧ inv seed t ∧ Invariant.facts t view ∧ decreases mode variant t s) s K

theorem Proves.loop (u : Source) (lib : Interface) (mode : Correctness) (bound : Scope)
    (site : Site) (view : Invariant) (fit : Invariant.Fits u site view)
    (inv : Values → Values → Prop) (variant : Variant)
    (body : Condition → Condition)
    (step : ∀ C : Scope, C ≤ bound → ∀ next,
      Proves u lib mode C.prior site next → Proves u lib mode C site (body next)) :
    Proves u lib mode bound site (cycleCondition mode view inv variant body) := by
  rintro scope sub le i code linked slots seed K ⟨init,first,preserve⟩
  let valid (C : Scope) (s : Values) := inv seed s → ∀ j : Image, j.body = u.body → ∀ calls : Calls j lib,
    StmtWP u.loans j site.control site.live s K calls.reserve (Invariant.input s view) C
  have iteration (C : Scope) (small : C ≤ scope) (s : Values)
      (ih : ∀ t, decreases mode variant t s → valid C.prior t) : valid C s := by
    intro held j current providers
    let back : Condition := fun t Q =>
      Q = K ∧ inv seed t ∧ Invariant.facts t view ∧ decreases mode variant t s
    have guarded : Proves u lib mode C.prior site back := by
      rintro D under _ callee same imports _ t _ ⟨rfl,next,holds,lt⟩
      exact Invariant.close fit same holds ((ih t lt next callee same imports).restrict under)
    exact Invariant.expose fit current fun h =>
      step C (Scope.trans small sub) back guarded C (Scope.refl _) (Scope.trans small le)
        j current providers slots s K (preserve s held h)
  suffices ok : ∀ s, valid scope s from Invariant.close fit code first (ok seed init i code linked)
  cases mode with
  | total =>
    intro s
    induction s using (measure (variant.getD (fun _ => 0))).wf.induction with
    | h s ih =>
      apply iteration scope (Scope.refl _) s
      intro t drop held j same imports
      have lt : (variant.getD (fun _ => 0)) t < (variant.getD (fun _ => 0)) s := by
        cases variant <;> simp [decreases] at drop ⊢
        exact drop
      exact (ih t lt held j same imports).restrict scope.earlier
  | «partial» =>
    apply Scope.coinduct (fun C => ∀ s, valid C s) le
    · intro C _ cover s held j same providers f h k gs F ready budget outside
      constructor
      intro m E Φ R stage allowed
      obtain ⟨D,mem,_,ok⟩ := cover stage allowed
      exact (ok s held j same providers f h k gs F ready budget outside).run E Φ R stage mem
    · exact fun C small ih s => iteration C small s fun t _ => ih t

/-- The default automation keeps initialized word bounds, unchanged
observations and any explicit local claims at the header. Other clients
can instantiate `Proves.loop` with arbitrary predicates and measures. -/
structure LoopHint where
  bounds : List (Nat × ScalarType)
  fixed : List Nat
  claims : List Scalar
  limits : List (Nat × Scalar)
  rank : Option Scalar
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

def variant (hint : LoopHint) : Variant := hint.rank.map fun r s => (r.eval s).toNat

end LoopHint
end Svr.VC
