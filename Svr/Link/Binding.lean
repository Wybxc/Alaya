import Svr.Logic.Program.Provides

/-! Bind the public requirements of an open client to concrete, certified images. -/
namespace Svr.Link
open Svr.Semantics Svr.Spec Svr.Logic Svr.Logic.Memory

/- Lookup and stack bounds depend on the table of images alone. A slot can
carry a field view or a ghost-indexed family of arbitrary spatial contracts. -/
universe u
variable {α : Type u} {R : Image → α → Prop}

inductive Linked (R : Image → α → Prop) : List α → List Image → Prop where
  | nil : Linked R [] []
  | cons {image api rest images} :
      R image api → Linked R rest images → Linked R (api :: rest) (image :: images)

theorem Linked.lookup {lib : List α} {images : List Image} (h : Linked R lib images)
    {slot : Nat} {api : α} (get : lib[slot]? = some api) :
    ∃ image, images[slot]? = some image ∧ R image api := by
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
structure SlotBinding (R : Image → α → Prop) (i : Image) (lib : List α) (images : List Image) : Prop where
  resolved : i.entry.imports.mapM i.program.image = some images
  linked : Linked R lib images
  capacity : importsCost images ≤ i.reserve

def Supplied (R : Image → α → Prop) (i : Image) (lib : List α) : Prop :=
  ∀ (slot : Nat) (api : α), lib[slot]? = some api →
    ∃ callee, i.target slot = some callee ∧ callee.cost ≤ i.reserve ∧ R callee api

variable {i : Image} {lib : List α} {images : List Image}

theorem resolvedTarget (b : i.entry.imports.mapM i.program.image = some images) (slot : Nat) :
    i.target slot = images[slot]? := by
  obtain ⟨len,lookup⟩ := traverse.mp b
  unfold Image.target
  cases atSlot : i.entry.imports[slot]? with
  | some id => exact lookup slot id atSlot
  | none =>
    have bound := List.getElem?_eq_none_iff.mp atSlot
    exact (List.getElem?_eq_none (show images.length ≤ slot by omega)).symm

theorem SlotBinding.target (b : SlotBinding R i lib images) (slot : Nat) :
    i.target slot = images[slot]? := resolvedTarget b.resolved slot

theorem SlotBinding.identity (b : SlotBinding R i lib images) :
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

theorem SlotBinding.imports (b : SlotBinding R i lib images) : Supplied R i lib := by
  intro slot api get
  obtain ⟨j,entry,proof⟩ := b.linked.lookup get
  exact ⟨j,(b.target slot).trans entry,
    Nat.le_trans (import_bound (List.mem_of_getElem? entry)) b.capacity,proof⟩

abbrev Binding := SlotBinding Provides
abbrev Imports := Supplied Provides

def CFGCorrect (body : Body) (lib : Interface) (api : PublicSpec) : Prop :=
  ∀ i : Image, i.body = body → Imports i lib → Enough i → Provides i api

theorem CFGCorrect.bind {lib : Interface} {body : Body} {api : PublicSpec}
    (proof : CFGCorrect body lib api) (image : Image) (targets : List Image)
    (code : image.body = body) (binding : Binding image lib targets) (space : Enough image) :
    Provides image api ∧ targets.map Image.id = image.entry.imports :=
  ⟨proof image code binding.imports space, binding.identity⟩

end Svr.Link
