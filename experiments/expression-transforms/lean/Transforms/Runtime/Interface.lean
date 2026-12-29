import Svr.Spec.Contract
import Transforms.Runtime.Source

namespace Transforms.Runtime
open Laws.Math.Expressions

def spec : Svr.Spec.Contract Expr Expr where
  pre := Valid
  post e out := Valid out ∧ ∀ ρ, e.eval ρ = out.eval ρ

/-- Both parts must hold for the same syntax tree. -/
def Implements (file : String) (p : Program) (c : Svr.Spec.Contract Expr Expr) : Prop :=
  (crateRoot = "#![forbid(unsafe_code)]\npub mod simplifier;\n\n#[cfg(feature = \"spec\")]\npub mod model;\n" ∧ render p = file) ∧
    c.Refines (Runs p)

def fits : Expr → Bool
  | .const c => decide (-(2^63 : Int) ≤ c ∧ c < (2^63 : Int))
  | .var i => decide (i < 2^64)
  | .add a b | .mul a b => fits a && fits b

theorem fits_iff (e : Expr) : fits e = true ↔ Valid e := by
  induction e <;> simp_all [fits, Valid]

/-- The independently supplied theorem and this particular computation
are separate premises. A proof for one of them cannot replace the other. -/
theorem use_run (sound : Implements source simplify spec)
    (input output : Expr) (depth : Nat)
    (legal : fits input = true) (computed : run simplify depth input = .ok output)
    (_ : Alaya.TyEnv 0) (ρ : Nat → Int) : input.eval ρ = output.eval ρ :=
  (sound.2 input output ((fits_iff _).mp legal) ⟨depth, computed⟩).2 ρ

run_meta Alaya.Language.audit [``fits_iff, ``use_run]

end Transforms.Runtime
