import Svr.Logic.Program.Rules
import Alaya.BI.Logic

/-! The host owns the effect. A producer establishes a separating cut.
    On return it receives only a result backed by the checked trace. -/
namespace Svr.Logic.Spatial
open Svr.Semantics (Machine)
open Svr.Semantics.Boundary Noel Jingle.Std
open scoped Noel.Logic

/- A result is a completed subcomputation at the actual continuation.
   Even a proof of all the BI obligations below cannot supply a step or an audit. -/
abbrev Completion (c : Machine) (gs : Accounts) (post : Outcome) :=
  { r : Machine × Accounts // post r.1 r.2 ∧ Audited c gs r.1 r.2 }

/-- Shared consumer of a contextual proof at an open, audited fragment.
    The end of the fragment may be another program point rather than a return.
    Both changes of the execution guard are explicit basic updates. -/
def forFragment [Model] (G : Memory.Footprint) (c : Machine) (gs : Accounts) (post : Outcome)
    (k : Completion c gs post → SpatialProp) : SpatialProp :=
  BasicUpdate.upd (Alaya.BI.obligations inferInstance (owns G c.heap gs)
    (fun r : Completion c gs post => owns G r.val.1.heap r.val.2)
    (fun r => BasicUpdate.upd (k r)))

theorem through [Model] {scope : Scope} {stage : Stage} (ok : stage ∈ scope) {G : Memory.Footprint} {c : Machine} {gs : Accounts}
    {post : Outcome} (run : Triple G c gs post scope)
    {src R : SpatialProp} {E : CoPset} {Q : Output → SpatialProp}
    {k : Completion c gs post → SpatialProp}
    (arrange : src ⊢ₙ forFragment G c gs post k)
    (cont : ∀ x : Completion c gs post,
      k x ∗ₙ R ⊢ₙ stage.check E (.active x.val.1.config) Q) :
    src ∗ₙ R ⊢ₙ stage.check E (.active c.config) Q := by
  let q := fun r : Completion c gs post => owns G r.val.1.heap r.val.2
  let next := fun r : Completion c gs post => BasicUpdate.upd (k r)
  refine before (Complete.trans (BI.sep_mono_left arrange) BasicUpdate.frame_right) ?_
  refine Complete.trans BI.sep_assoc.mp (run.run E Q (Alaya.BI.saved inferInstance q next ∗ₙ R) stage ok ?_)
  intro d hs h trace
  let x : Completion c gs post := ⟨(d, hs), h, trace⟩
  refine Complete.trans BI.sep_assoc.mpr ?_
  exact before (Complete.trans (BI.sep_mono_left (Alaya.BI.resume q next x)) BasicUpdate.frame_right)
    (cont x)

/-- The verifier fixes the guards, the permitted returns and the trace. -/
theorem Triple.cut {scope : Scope} {F G : Memory.Footprint} {c : Machine} {gs : Accounts} {post : Outcome}
    (arrange : ∀ [_m : Model],
      owns F c.heap gs ⊢ₙ forFragment G c gs post (fun x => owns F x.val.1.heap x.val.2))
    (run : Triple G c gs post scope) : Triple F c gs post scope := by
  constructor
  intro m E Q R stage ok cont
  exact through ok run arrange (fun x => cont _ _ x.property.1 x.property.2)


end Svr.Logic.Spatial
