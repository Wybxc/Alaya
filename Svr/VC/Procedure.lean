import Svr.VC.Inspect
import Svr.Link.Binding
import Svr.Logic.Program.Invoke

/-! The client sees a Rust signature and a family of contracts indexed
by mathematical data. Its proof is open in the implementation of each
slot. Only linking supplies the corresponding physical execution proofs. -/
namespace Svr.VC.Resource
open Svr.Semantics Svr.Rust Svr.Logic Svr.Logic.Spatial Svr.Spec Noel

abbrev Contract := (A : Type) → BI A → Conditions A

structure Procedure where
  signature : Svr.Rust.Signature
  Ghost : Type
  family : Ghost → Contract

def Implements (i : Image) (p : Procedure) : Prop :=
  i.body.cfg.signature = p.signature ∧
  ∀ g, ∀ [_m : Model], Conditions.Checked i (p.family g SpatialProp inferInstance)

structure OpenSource extends Source where
  slots : List Procedure
  typed : toSource.body.imports = slots.map Procedure.signature

/-- Choosing an instance is existential. The continuation must handle
every actual observation and may keep a separate frame. -/
def invoke {A : Type} (b : BI A) (p : Procedure) (views : Cells A)
    (input : Values) (after : Values → A) : A :=
  Alaya.BI.existsOf b fun g =>
    let api := p.family g A b
    Alaya.BI.obligations b (api.pre views input)
      (returned b p.signature (api.post views input)) after

/-- A canonical field vector makes symbolic projection of the result
reduce even before the actual return value is known. -/
def vector (sg : Svr.Rust.Signature) (r : Values) := ofFields (snapshot r 0 sg.outputs.length)

theorem vector_eq {sg r} (typed : Observed sg r) : vector sg r = r := by
  unfold vector
  rw [← typed.2]
  cases r with
  | mk data =>
    rw [show snapshot ⟨data⟩ 0 data.length = data from snapshot_fields data]
    rfl

end Svr.VC.Resource
