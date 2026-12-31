import Svr.Link.Calls
import Alaya.Language.Audit

/-! Close a family of open body proofs by induction on an upper bound
for the rank of the next invocation. Each recursive import must denote
a member of the same family and meet its strictly lower bound. External
calls may use their full contract. The physical stack is accounted for
independently of termination of any loop inside the family. -/
namespace Svr.Link.Recursive
open Svr.Semantics Svr.Rust Svr.Spec Svr.Logic Svr.Logic.Memory

/-- This restriction is private to the induction. A client always sees
the original precondition, with no additional ghost argument. -/
def below (api : PublicSpec) (rank : Scalar) (k : Nat) : PublicSpec :=
  {api with requires := fun s => api.requires s ∧ (rank.eval s).toNat < k}

theorem pre_below (api : PublicSpec) (rank : Scalar) (k : Nat) (s : Values) :
    (below api rank k).contract.pre s ↔ api.contract.pre s ∧ (rank.eval s).toNat < k := by
  simp only [below,PublicSpec.contract,PublicSpec.inputClaims]
  cases api.before <;> simp [Declaration.restrict,and_left_comm,and_comm]

structure Request where
  api : PublicSpec
  rank : Option Scalar

def Request.atDepth (k : Nat) (r : Request) : PublicSpec :=
  match r.rank with
  | none => r.api
  | some rank => below r.api rank k

def Ranked (body : Body) (slots : List Request) (api : PublicSpec) (rank : Scalar) :=
  ∀ k, CheckedBody body (slots.map (Request.atDepth k)) (below api rank (k+1))

def Bounded (api : PublicSpec) (rank : Scalar) (cap : Nat) :=
  ∀ s, api.contract.pre s → (rank.eval s).toNat < cap

structure Member where
  image : Image
  api : PublicSpec
  rank : Scalar

variable {group : List Member} {outside frame cap k : Nat} {x : Member}

def budget (outside frame k : Nat) := k * frame + outside

def Ready (group : List Member) (outside frame k : Nat) : Prop :=
  ∀ a ∈ group, Available a.image (below a.api a.rank k) (budget outside frame k)

/-- Both constructors check the image selected by the *actual* import table.
An internal edge carries membership, never an unconditional provider. -/
inductive Slot (group : List Member) (outside : Nat) : Image → Request → Prop where
  | external {i api} : Provides i api → i.cost ≤ outside → Slot group outside i ⟨api,none⟩
  | internal {a : Member} : a ∈ group → Slot group outside a.image ⟨a.api,some a.rank⟩

theorem Slot.availableAt {i : Image} {req : Request}
    (p : Slot group outside i req) (ih : Ready group outside frame k) :
    Available i (Request.atDepth k req) (budget outside frame k) := by
  cases p with
  | external proved fits => exact available proved (Nat.le_trans fits (Nat.le_add_left ..))
  | internal mem => exact ih _ mem

def calls {slots : List Request} {i : Image} {images : List Image}
    (resolved : i.entry.imports.mapM i.program.image = some images)
    (bound : Linked (Slot group outside) slots images)
    (ih : Ready group outside frame k) : Calls i (slots.map (Request.atDepth k)) where
  reserve := budget outside frame k
  lookup idx api entry := by
    rw [List.getElem?_map] at entry
    obtain ⟨req,atSlot,rfl⟩ := Option.map_eq_some_iff.mp entry
    obtain ⟨j,target,p⟩ := bound.lookup atSlot
    exact ⟨j,(resolvedTarget resolved idx).trans target,p.availableAt ih⟩

structure Step (group : List Member) (outside frame cap : Nat) (x : Member) : Prop where
  signature : x.image.body.cfg.signature = x.api.signature
  checked : WellFormed x.image.body
  enough : Enough x.image
  bounded : Bounded x.api x.rank cap
  fits : budget outside frame cap ≤ x.image.cost
  localCost : objectCost x.image.body.cfg.objects ≤ frame
  entry : ∀ k, Ready group outside frame k →
    CheckedEntry x.image (below x.api x.rank (k+1)) (budget outside frame k)

theorem step (group : List Member) (outside frame cap : Nat) (x : Member)
    (slots : List Request) (images : List Image)
    (proof : Ranked x.image.body slots x.api x.rank)
    (resolved : x.image.entry.imports.mapM x.image.program.image = some images)
    (linked : Linked (Slot group outside) slots images)
    (bounded : Bounded x.api x.rank cap)
    (localCost : objectCost x.image.body.cfg.objects ≤ frame)
    (capacity : budget outside frame cap ≤ x.image.cost)
    (enough : Enough x.image) : Step group outside frame cap x := by
  refine ⟨(proof 0).signature,(proof 0).checked,enough,bounded,capacity,localCost,?_⟩
  exact fun k ih => (proof k).entry x.image rfl (calls resolved linked ih)

theorem Step.advance (p : Step group outside frame cap x) (k : Nat)
    (ih : Ready group outside frame k) :
    Available x.image (below x.api x.rank (k+1)) (budget outside frame (k+1)) := by
  have localCost := p.localCost
  refine ⟨p.signature, fun s pre => ((p.entry k ih).invoke p.signature p.checked s pre).weaken ?_⟩
  change objectCost x.image.body.cfg.objects + budget outside frame k ≤ budget outside frame (k+1)
  unfold budget
  rw [Nat.succ_mul]
  omega

inductive Steps (group : List Member) (outside frame cap : Nat) : List Member → Prop where
  | nil : Steps group outside frame cap []
  | cons {x xs} : Step group outside frame cap x → Steps group outside frame cap xs →
      Steps group outside frame cap (x :: xs)

theorem Steps.get {xs} (h : Steps group outside frame cap xs) (mem : x ∈ xs) :
    Step group outside frame cap x := by
  induction h with
  | nil => contradiction
  | cons head _ tail =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact head
    · exact tail later

theorem ready (steps : Steps group outside frame cap group) (n : Nat) : Ready group outside frame n := by
  induction n with
  | zero =>
    intro a mem
    refine ⟨(steps.get mem).signature,fun s pre => ?_⟩
    exact (Nat.not_lt_zero _ ((pre_below ..).mp pre).2).elim
  | succ n ih => exact fun _ mem => (steps.get mem).advance n ih

theorem contains (group : List Member) (index : Nat) (x : Member)
    (ok : group[index]? = some x) : x ∈ group := List.mem_of_getElem? ok

theorem provide (steps : Steps group outside frame cap group) (mem : x ∈ group) :
    Provides x.image x.api := by
  have p := steps.get mem
  obtain ⟨loans,valid,init,body⟩ := p.entry (cap-1) (ready steps _)
  refine ⟨p.signature,p.checked,p.enough,loans,valid,init,?_⟩
  intro s pre f h k gs F hold room framed
  have lt := p.bounded s pre
  have claim : (below x.api x.rank (cap-1+1)).contract.pre s :=
    (pre_below ..).mpr ⟨pre,by omega⟩
  have enough : budget outside frame (cap-1) ≤ x.image.reserve := by
    have fits := p.fits
    have localCost := p.localCost
    rw [show cap = cap-1+1 by omega] at fits
    unfold budget Image.cost at *
    rw [Nat.succ_mul] at fits
    omega
  exact body s claim f h k gs F hold (room.mono enough) framed

run_meta Alaya.Language.audit [``step, ``ready, ``provide]
end Svr.Link.Recursive
