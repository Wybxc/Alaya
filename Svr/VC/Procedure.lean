import Svr.VC.Inspect
import Svr.Link.Binding
import Svr.Logic.Program.Invoke
import Svr.Logic.Program.Fields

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
  mode : Correctness := .total
  effect : HeapEffect := .stable

def Implements (i : Image) (p : Procedure) : Prop :=
  i.body.cfg.signature = p.signature ∧
  ∀ g, ∀ [_m : Model], Conditions.Checked i (p.family g SpatialProp inferInstance) p.mode p.effect

/-- A public field contract is a procedure with no ghost arguments.
Its loans are already part of the ABI and require no extra BI cell. -/
def Procedure.fields (api : PublicSpec) : Procedure :=
  ⟨api.signature,Unit,fun _ _ b => Conditions.fields b api,api.mode,.stable⟩

theorem Implements.fields (i : Image) (api : PublicSpec) (p : Provides i api) :
    Implements i (.fields api) :=
  ⟨p.signature,fun _ [_] => Conditions.ofFields p⟩

structure OpenSource extends Source where
  slots : List Procedure
  mode : Correctness
  restart : HeapEffect
  typed : toSource.body.imports = slots.map Procedure.signature

def pending {A : Type} (b : BI A) (p : Procedure) (views : Cells A)
    (input : Values) (after : Values → A) (g : p.Ghost) : A :=
  let api := p.family g A b
  Alaya.BI.obligations b (api.pre views input)
    (returned b p.signature (api.post views input)) after

/-- Choosing an instance is existential. The continuation must handle
every actual observation and may keep a separate frame. -/
def invoke {A : Type} (b : BI A) (p : Procedure) (views : Cells A)
    (input : Values) (after : Values → A) : A :=
  Alaya.BI.existsOf b (pending b p views input after)

/-- Higher-order subsumption is itself a proof of the operation's spatial
premise. It can frame part of the promised resources through the call. -/
def Refines (p q : Procedure) (index : q.Ghost → p.Ghost) : Prop :=
  p.signature = q.signature ∧ p.mode.covers q.mode ∧ q.effect.covers p.effect ∧
  ∀ g (A : Type) (b : BI A) (view : Cells A) (s : Values),
    fits s 0 p.signature.inputs →
    let spec := q.family g A b
    Alaya.BI.entails b (spec.pre view s)
      (pending b p view s (spec.post view s) (index g))

theorem Implements.adapt {i : Image} {p q : Procedure} {index : q.Ghost → p.Ghost}
    (provider : Implements i p) (ok : Refines p q index) : Implements i q := by
  refine ⟨provider.1.trans ok.1,?_⟩
  intro g m
  have checked := provider.2 (index g) (_m := m)
  obtain ⟨loans,valid,active,fee,budget,exec⟩ := checked.runs
  refine ⟨checked.layout,loans,valid,active,fee,ok.2.2.1.trans budget,?_⟩
  intro a accepted
  let view := cells (Conditions.bases i.body.cfg.signature a)
  have adapt := ok.2.2.2 g SpatialProp inferInstance view a.input (by rw [← provider.1]; exact accepted.1)
  unfold pending at adapt
  rw [← provider.1] at adapt
  exact Executes.strengthen adapt ((exec a accepted).restrict (Scope.covers ok.2.1)).adapt

run_meta Alaya.Language.audit [``Implements.adapt]

/-- A canonical field vector makes symbolic projection of the result
reduce even before the actual return value is known. -/
def vector (sg : Svr.Rust.Signature) (r : Values) := ofFields (snapshot r 0 sg.outputs.length)

theorem vector_eq {sg r} (typed : Observed sg r) : vector sg r = r := by
  unfold vector
  rw [← typed.2.1]
  cases r with
  | mk data =>
    rw [show snapshot ⟨data⟩ 0 data.length = data from snapshot_fields data]
    rfl

end Svr.VC.Resource
