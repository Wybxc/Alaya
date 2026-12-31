import Svr.Logic.Program.Call

/-! Clients consume an open spatial specification. A provider proves a
Noel rule in every admissible calling context, including a nonempty stack.
The functional correctness theorem is derived later by adequacy. -/
namespace Svr.Logic
open Svr.Semantics Svr.Spec Memory

structure Provides (image : Image) (api : PublicSpec) : Prop where
  signature : image.body.cfg.signature = api.signature
  checked : WellFormed image.body
  enough : Enough image
  invoke : ∀ s, api.contract.pre s → Invoke image s (api.contract.post s) image.cost (.full api.mode)

structure Available (image : Image) (api : PublicSpec) (n : Nat) : Prop where
  signature : image.body.cfg.signature = api.signature
  invoke : ∀ s, api.contract.pre s → Invoke image s (api.contract.post s) n (.full api.mode)

variable {i : Image} {n : Nat}

theorem Available.call {api : PublicSpec} (p : Available i api n) {s : Values} {K : Values → Prop}
    (h : api.contract.call s K) :
    Invoke i s (fun r => fits r 0 i.body.cfg.signature.outputs ∧
      r.data.length = i.body.cfg.signature.outputs.length ∧ K r) n (.full api.mode) := by
  refine (p.invoke s h.1).mono ?_
  intro r post
  rw [p.signature]
  exact ⟨post.1,post.2.1,h.2 r post⟩

namespace Provides
variable {image : Image} {api : PublicSpec}

theorem inputs (p : Provides image api) : Representable api.signature.inputs := by
  rw [← p.signature]
  exact p.checked.2.2.2.2.1

theorem outputs (p : Provides image api) : Representable api.signature.outputs := by
  rw [← p.signature]
  exact p.checked.2.2.2.2.2

theorem call (p : Provides image api) {s : Values} {K : Values → Prop} (h : api.contract.call s K) :
    Invoke image s (fun r => fits r 0 image.body.cfg.signature.outputs ∧
      r.data.length = image.body.cfg.signature.outputs.length ∧ K r) image.cost (.full api.mode) :=
  (Available.mk p.signature p.invoke).call h

theorem refine {impl : PublicSpec} (p : Provides image impl) (h : Refines impl api) :
    Provides image api := by
  refine ⟨p.signature.trans h.signature,p.checked,p.enough,?_⟩
  intro s pre
  exact ((p.invoke s (h.pre s pre)).restrict (Spatial.Scope.covers h.guarantee)).mono fun r post => h.post s r pre post

end Provides

end Svr.Logic
