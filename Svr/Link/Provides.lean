import Svr.Logic.Program.Call

/-! Clients consume an open spatial specification. A provider proves a
Noel rule in every admissible calling context, including a nonempty stack.
The functional correctness theorem is derived later by adequacy. -/
namespace Svr.Link
open Svr.Semantics Svr.Spec Svr.Logic Svr.Logic.Memory

structure Provides (image : Image) (api : PublicSpec) : Prop where
  signature : image.body.cfg.signature = api.signature
  checked : WellFormed image.body
  enough : Enough image
  invoke : ∀ s, api.contract.pre s → Invoke image s (api.contract.post s)

namespace Provides
variable {image : Image} {api : PublicSpec}

theorem inputs (p : Provides image api) : Representable api.signature.inputs := by
  rw [← p.signature]
  exact p.checked.2.2.2.2.1

theorem outputs (p : Provides image api) : Representable api.signature.outputs := by
  rw [← p.signature]
  exact p.checked.2.2.2.2.2

theorem call (p : Provides image api) {s : Values} {K : Values → Prop} (h : api.contract.call s K) :
    Invoke image s fun r => fits r 0 image.body.cfg.signature.outputs ∧
      r.data.length = image.body.cfg.signature.outputs.length ∧ K r := by
  refine (p.invoke s h.1).mono ?_
  intro r post
  rw [p.signature]
  exact ⟨post.1,post.2.1,h.2 r post⟩

theorem refine {impl : PublicSpec} (p : Provides image impl) (h : Refines impl api) :
    Provides image api := by
  refine ⟨p.signature.trans h.signature,p.checked,p.enough,?_⟩
  intro s pre
  exact (p.invoke s (h.pre s pre)).mono fun r post => h.post s r pre post

end Provides

inductive Linked : Interface → List Image → Prop where
  | nil : Linked [] []
  | cons {image api rest images} :
      Provides image api → Linked rest images → Linked (api :: rest) (image :: images)

theorem Linked.lookup {lib : Interface} {images : List Image} (h : Linked lib images)
    {slot : Nat} {api : PublicSpec} (get : lib[slot]? = some api) :
    ∃ image, images[slot]? = some image ∧ Provides image api := by
  induction h generalizing slot with
  | nil => simp at get
  | cons p _ ih =>
    cases slot with
    | zero =>
      simp at get
      subst_vars
      exact ⟨_, rfl, p⟩
    | succ i => exact ih (slot := i) get

structure Binding (ids : List String) (lib : Interface) (images : List Image) : Prop where
  identity : images.map Image.id = ids
  linked : Linked lib images

def CFGCorrect (body : Body) (lib : Interface) (api : PublicSpec) : Prop :=
  ∀ id images, Linked lib images → Enough (.link id body images) → Provides (.link id body images) api

theorem CFGCorrect.bind {body : Body} {lib : Interface} {api : PublicSpec}
    (proof : CFGCorrect body lib api) (id : String) (ids : List String) (images : List Image)
    (binding : Binding ids lib images) (space : Enough (.link id body images)) :
    Provides (.link id body images) api ∧ images.map Image.id = ids :=
  ⟨proof id images binding.linked space, binding.identity⟩

end Svr.Link
