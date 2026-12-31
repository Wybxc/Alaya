import Svr.Logic.Program.Call

/-! Clients consume an open spatial specification. A provider proves a
Noel rule in every admissible calling context, including a nonempty stack.
The functional correctness theorem is derived later by adequacy. -/
namespace Svr.Logic
open Svr.Semantics Svr.Spec Memory

/-- Keep the checked entry judgment alongside its unique loan schedule.
It can serve a field caller or a caller with arbitrary additional BI
resources, without another verification of the code. -/
def CheckedEntry (i : Image) (api : PublicSpec) (reserve : Nat) :=
  ∃ loans, validateSchedule i.body loans = .ok () ∧
    LifetimeLogic.Trace [] (acquire i.body) (roots i.body) ∧
    ∀ s, api.contract.pre s →
      StmtWP loans i i.body.entry (roots i.body) (gather s i.body.cfg.signature.order)
        (api.contract.post s) reserve privateFrame (.full api.mode)

theorem CheckedEntry.invoke {i : Image} {api : PublicSpec} {reserve : Nat}
    (run : CheckedEntry i api reserve) (sig : i.body.cfg.signature = api.signature)
    (wf : WellFormed i.body) (s : Values) (h : api.contract.pre s) :
    Invoke i s (api.contract.post s) (objectCost i.body.cfg.objects + reserve) (.full api.mode) := by
  obtain ⟨_,valid,initial,body⟩ := run
  exact StmtWP.invoke wf (by rw [sig]; exact h.1) valid initial (body s h)

structure Provides (image : Image) (api : PublicSpec) : Prop where
  signature : image.body.cfg.signature = api.signature
  checked : WellFormed image.body
  enough : Enough image
  entry : CheckedEntry image api image.reserve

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

theorem invoke (p : Provides image api) (s : Values) (pre : api.contract.pre s) :
    Invoke image s (api.contract.post s) image.cost (.full api.mode) :=
  p.entry.invoke p.signature p.checked s pre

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
  obtain ⟨loans,valid,init,body⟩ := p.entry
  refine ⟨loans,valid,init,?_⟩
  intro s pre f t k gs F ready room frame
  have run := (body s (h.pre s pre)).restrict (Spatial.Scope.covers h.guarantee)
  refine (run f t k gs F ready room frame).mono ?_
  rintro _ _ ⟨r,eq,same,ret,ptr,post⟩
  exact ⟨r,eq,same,ret,ptr,h.post s _ pre post⟩

end Provides

end Svr.Logic
