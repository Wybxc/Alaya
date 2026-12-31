import Lean.ToExpr

namespace Svr.Spec

/-- Only executable programs have a correctness mode. The declaration
of a logical definition or proof still requires totality. -/
inductive Correctness where
  | «partial»
  | total
  deriving Repr, DecidableEq, Inhabited, Lean.ToExpr

/-- The first argument is the public guarantee of a provider. -/
def Correctness.covers (provided requested : Correctness) : Prop :=
  requested = .partial ∨ provided = .total

instance (p r : Correctness) : Decidable (p.covers r) := by
  unfold Correctness.covers
  infer_instance

theorem Correctness.refl (mode : Correctness) : mode.covers mode := by
  cases mode <;> simp [covers]

end Svr.Spec
