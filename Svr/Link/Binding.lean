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

/-- Every slot in an open proof refers to a provider in the same program.
The kernel checks actual lookup, the provider proof, and the space bound. -/
structure Binding (i : Image) (lib : Interface) (images : List Image) : Prop where
  resolved : i.entry.imports.mapM i.program.image = some images
  linked : Linked lib images
  capacity : importsCost images ≤ i.reserve

def Imports (i : Image) (lib : Interface) : Prop :=
  ∀ (slot : Nat) (api : PublicSpec), lib[slot]? = some api →
    ∃ callee, i.target slot = some callee ∧ callee.cost ≤ i.reserve ∧ Provides callee api

variable {i : Image} {lib : Interface} {images : List Image}

theorem Binding.target (b : Binding i lib images) (slot : Nat) :
    i.target slot = images[slot]? := by
  obtain ⟨len,lookup⟩ := traverse.mp b.resolved
  unfold Image.target
  cases atSlot : i.entry.imports[slot]? with
  | some id => exact lookup slot id atSlot
  | none =>
    have bound := List.getElem?_eq_none_iff.mp atSlot
    exact (List.getElem?_eq_none (show images.length ≤ slot by omega)).symm

theorem Binding.identity (b : Binding i lib images) :
    images.map Image.id = i.entry.imports := by
  apply List.ext_getElem?
  intro slot
  rw [List.getElem?_map]
  have target := b.target slot
  cases get : images[slot]? with
  | some j => exact (Image.target_program (target.trans get)).2.symm
  | none =>
    have len := (traverse.mp b.resolved).1
    have bound := List.getElem?_eq_none_iff.mp get
    exact (List.getElem?_eq_none (show i.entry.imports.length ≤ slot by omega)).symm

theorem Binding.imports (b : Binding i lib images) : Imports i lib := by
  intro slot api get
  obtain ⟨j,entry,proof⟩ := b.linked.lookup get
  exact ⟨j,(b.target slot).trans entry,
    Nat.le_trans (import_bound (List.mem_of_getElem? entry)) b.capacity,proof⟩

def CFGCorrect (body : Body) (lib : Interface) (api : PublicSpec) : Prop :=
  ∀ i : Image, i.body = body → Imports i lib → Enough i → Provides i api

theorem CFGCorrect.bind {body : Body} {api : PublicSpec}
    (proof : CFGCorrect body lib api) (image : Image) (targets : List Image)
    (code : image.body = body) (binding : Binding image lib targets) (space : Enough image) :
    Provides image api ∧ targets.map Image.id = image.entry.imports :=
  ⟨proof image code binding.imports space, binding.identity⟩

end Svr.Link
