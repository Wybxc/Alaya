import Svr.Logic.Program.Spec

/-! Both elaborators export a rule for every heap model and adequate
stack budget. The contract can depend on that budget. It cannot select
the correctness mode or inspect the implementation. -/
namespace Svr.Logic
open Svr.Spec Svr.Semantics Svr.Semantics.Boundary Spatial Noel
open scoped Noel.Logic

abbrev FunctionFamily := ∀ [_m : Model], Nat → FunctionSpec

def TypedFunction (image : Image) (mode : Correctness) (spec : FunctionFamily) : Prop :=
  ∀ [_m : Model] n, image.cost ≤ n → Satisfies image (spec n) mode

namespace TypedFunction
variable {i : Image} {mode : Correctness} {s t : FunctionFamily}

theorem weaken (proof : TypedFunction i mode s) {requested} (le : mode.covers requested) :
    TypedFunction i requested s :=
  fun [_] n enough => (proof n enough).weaken le

theorem frame (proof : TypedFunction i mode s)
    (R : ∀ [_m : Model], Arguments → SpatialProp) :
    TypedFunction i mode (fun [_] n => (s n).frame R) :=
  fun [_] n enough => (proof n enough).frame R

theorem consequence (proof : TypedFunction i mode s)
    (same : ∀ [_m : Model] n, (s n).signature = (t n).signature)
    (pre : ∀ [_m : Model] n a, (t n).pre a ⊢ₙ (s n).pre a)
    (post : ∀ [_m : Model] n a r, (s n).post a r ⊢ₙ (t n).post a r) :
    TypedFunction i mode t :=
  fun [_] n enough => (proof n enough).consequence (same n) (pre n) (post n)

end TypedFunction
end Svr.Logic
