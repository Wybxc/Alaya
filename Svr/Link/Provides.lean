import Svr.Logic.Borrow.Execution
import Svr.Spec.Public
import Svr.Semantics.ABI

/-! Slots are local to a body. The client quantifies over providers for
these slots. Closing the program additionally checks the compiler identities. -/
namespace Svr.Link
open Svr.Semantics Svr.Spec Svr.Logic

structure Provides (image : Image) (api : PublicSpec) : Prop where
  layout : image.body.cfg.layout = api.layout
  inputs : Representable api.layout.inputs
  outputs : Representable api.layout.outputs
  execute : ∀ s, api.contract.pre s → ∃ r, Execution image s r ∧ api.contract.post s r

/-- Discharge a client's call on the result of the linked execution. -/
theorem Provides.call {image : Image} {api : PublicSpec} (p : Provides image api)
    {s : Store} {K : Store → Prop} (h : api.contract.call s K) :
    ∃ r, Execution image s r ∧ K r := by
  obtain ⟨r, ran, ok⟩ := p.execute s h.1
  exact ⟨r, ran, h.2 r ok⟩

theorem Provides.refine {image : Image} {impl api : PublicSpec}
    (p : Provides image impl) (h : Refines impl api) : Provides image api := by
  refine ⟨p.layout.trans h.layout, h.layout ▸ p.inputs, h.layout ▸ p.outputs, ?_⟩
  intro s pre
  obtain ⟨r, ran, ok⟩ := p.execute s (h.pre s pre)
  exact ⟨r, ran, h.post s r pre ok⟩

theorem Provides.valid {image : Image} {api : PublicSpec} (p : Provides image api) :
    api.contract.Valid := by
  intro s pre
  obtain ⟨r, _, ok⟩ := p.execute s pre
  exact ⟨r, ok⟩

def Implements (run : Nat → Store → Result) (api : PublicSpec) : Prop :=
  ∀ s, api.contract.pre s → ∃ r, (∃ n, ∀ fuel ≥ n, run fuel s = .returned r) ∧ api.contract.post s r

theorem Provides.implements {image : Image} {api : PublicSpec} (p : Provides image api) :
    Implements image.run api := by
  intro s pre
  obtain ⟨r, ran, ok⟩ := p.execute s pre
  exact ⟨r, (ran.runs []).returns, ok⟩

/-- A byte caller observes all and only the declared output slots, including
the final fields of any mutable arguments. -/
def ImplementsBytes (run : Nat → Radium.Value → ByteResult) (api : PublicSpec) : Prop :=
  ∀ input xs, decodeABI api.layout.inputs input = some xs → api.contract.pre (ofFields xs) →
    ∃ r output, api.contract.post (ofFields xs) r ∧
      decodeABI api.layout.outputs output = some (snapshot r 0 api.layout.outputs.length) ∧
      ∃ n, ∀ fuel ≥ n, run fuel input = .returned output

theorem Provides.implementsBytes {image : Image} {api : PublicSpec} (p : Provides image api) :
    ImplementsBytes image.runBytes api := by
  intro input xs decoded pre
  obtain ⟨r, ⟨n, run⟩, post⟩ := p.implements (ofFields xs) pre
  refine ⟨r, encodeABI api.layout.outputs r, post, decode_encodeABI p.outputs post.1, n, ?_⟩
  intro fuel ge
  simp only [Image.runBytes, p.layout, decoded, run fuel ge]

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
  ∀ id images, Linked lib images → Provides (.link id body images) api

theorem CFGCorrect.bind {body : Body} {lib : Interface} {api : PublicSpec}
    (proof : CFGCorrect body lib api) (id : String) (ids : List String) (images : List Image)
    (binding : Binding ids lib images) :
    Provides (.link id body images) api ∧ images.map Image.id = ids :=
  ⟨proof id images binding.linked, binding.identity⟩

end Svr.Link
