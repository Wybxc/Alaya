import Transforms.Runtime.Interface
import Transforms.Substitution.Execute

namespace Transforms.Substitution
open Laws.Math.Expressions

def legal (r : Request) : Prop :=
  Runtime.Valid r.input ∧ r.slot < 2^64 ∧ Runtime.Valid r.value

def fits (r : Request) :=
  Runtime.fits r.input && decide (r.slot < 2^64) && Runtime.fits r.value

theorem fits_iff (r : Request) : fits r = true ↔ legal r := by
  simp [fits, legal, Runtime.fits_iff, and_assoc]

def update (k : Nat) (v : Expr) (ρ : Nat → Int) (i : Nat) : Int :=
  if i = k then v.eval ρ else ρ i

def spec : Svr.Spec.Contract Request Expr where
  pre := legal
  post r out := Runtime.Valid out ∧
    ∀ ρ, r.input.eval (update r.slot r.value ρ) = out.eval ρ

def Implements (file : String) (p : Program) (c : Svr.Spec.Contract Request Expr) : Prop :=
  (render p = file ∧ Runtime.render Runtime.simplify = Runtime.source ∧
    Runtime.crateRoot = "#![forbid(unsafe_code)]\npub mod simplifier;\n\n#[cfg(feature = \"spec\")]\npub mod model;\n") ∧
  c.Refines (Runs p)

/-- A call through each logical contract, with arbitrary intermediate
values. The postcondition makes no mention of either implementation. -/
theorem continuation (r : Request) (h : legal r) :
    spec.call r (fun mid => Runtime.spec.call mid (fun out => spec.post r out)) := by
  refine ⟨h, fun mid first => ⟨first.1, fun out second => ?_⟩⟩
  exact ⟨second.1, fun ρ => (first.2 ρ).trans (second.2 ρ)⟩

/-- Specialize the same continuation to two *actual* evaluations.
All execution premises and both implementation theorems are required. -/
theorem use_both (sub : Implements source code spec)
    (simpProof : Runtime.Implements Runtime.source Runtime.simplify Runtime.spec)
    (r : Request) (mid out : Expr) (n m : Nat) (ok : fits r = true)
    (substRun : execute code r.slot r.value n r.input = .ok mid)
    (simpRun : Runtime.run Runtime.simplify m mid = .ok out)
    (_ : Alaya.TyEnv 0) (ρ : Nat → Int) :
    r.input.eval (update r.slot r.value ρ) = out.eval ρ := by
  have wp := continuation r ((fits_iff r).mp ok)
  have after := wp.2 mid (sub.2 r mid wp.1 ⟨n, substRun⟩)
  exact (after.2 out (simpProof.2 mid out after.1 ⟨m, simpRun⟩)).2 ρ

run_meta Alaya.Language.audit [``fits_iff, ``continuation, ``use_both]

end Transforms.Substitution
