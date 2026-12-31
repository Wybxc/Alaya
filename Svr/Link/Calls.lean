import Svr.Link.Binding
import Svr.Logic.Program.Recursion

/-! A body can be checked before any implementation is available. It
needs exactly one invocation rule per slot, with the budget remaining
*after* entry. For ordinary clients these rules come from providers.
For a recursive component they can also come from a smaller invocation. -/
namespace Svr.Link
open Svr.Semantics Svr.Spec Svr.Logic Svr.Logic.Memory

variable {i : Image} {api : PublicSpec} {n : Nat} {lib : Interface}

theorem available (p : Provides i api) (le : i.cost ≤ n) : Available i api n :=
  ⟨p.signature,fun s pre => (p.invoke s pre).weaken le⟩

/-- The reserve belongs to the current call stack, independent of the
execution fuel and the observation scope of WP. -/
structure Calls (i : Image) (lib : Interface) where
  reserve : Nat
  lookup : ∀ slot api, lib[slot]? = some api →
    ∃ callee, i.target slot = some callee ∧ Available callee api reserve

def Calls.ofImports (linked : Imports i lib) : Calls i lib where
  reserve := i.reserve
  lookup slot spec entry := by
    obtain ⟨callee,resolve,capacity,proof⟩ := linked slot spec entry
    exact ⟨callee,resolve,available proof capacity⟩

/-- A certificate against abstract calls. All code, signatures, and
scheduling premises are checked once, independently of the import proofs. -/
structure CheckedBody (body : Body) (lib : Interface) (api : PublicSpec) : Prop where
  signature : body.cfg.signature = api.signature
  checked : WellFormed body
  invoke : ∀ i : Image, i.body = body → ∀ calls : Calls i lib,
    Available i api (objectCost i.body.cfg.objects + calls.reserve)

theorem CheckedBody.close {body : Body} (c : CheckedBody body lib api) :
    CFGCorrect body lib api := by
  intro image code linked space
  have invoke := c.invoke image code (Calls.ofImports linked)
  exact ⟨invoke.signature,code.symm ▸ c.checked,space,invoke.invoke⟩

end Svr.Link
