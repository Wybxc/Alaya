import Svr.Logic.Program.Provides

/-! Bind the public requirements of an open client to concrete, certified images. -/
namespace Svr.Link
open Svr.Semantics Svr.Spec Svr.Logic Svr.Logic.Memory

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
