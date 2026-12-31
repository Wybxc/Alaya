import Svr.Logic.Memory.Fields
import Noel.Ghost.Ownership
import Noel.Vault.Invariant

/-! A resource algebra for the Radium heap. The world alone holds the
authoritative heap. A client can own a live allocation's metadata and
individual byte ranges independently, including ranges within one block.
An assertion on the contents says exactly what the client knows about them. -/
namespace Svr.Logic.Memory
open Svr.Semantics Radium

inductive Asset where
  | bytes (region : Region) (accepts : Value → Prop)
  | allocation (id : Nat) (base : Int) (size : Nat) (kind : Kind)

def Asset.holds (h : Heap) : Asset → Prop
  | .bytes a p => ∃ v, At h a v ∧ p v
  | .allocation id base size k => h.active id = some (base,size,k)

def Asset.apart : Asset → Asset → Prop
  | .bytes a _, .bytes b _ => a.Apart b
  | .allocation i .., .allocation j .. => i ≠ j
  -- An empty view still needs a live provenance at either endpoint.
  -- It cannot hide in the frame when the owner returns all bytes and
  -- consumes the allocation ticket to free the block.
  | .allocation i .., .bytes a _ | .bytes a _, .allocation i .. =>
    a.layout.size = 0 → a.loc.provenance ≠ .alloc i

theorem Asset.apart_symm {a b : Asset} (p : a.apart b) : b.apart a := by
  cases a <;> cases b
  · exact Region.Apart.symm p
  · exact p
  · exact p
  · exact Ne.symm p

/-- One execution thread has the stack reservation. At a call boundary
its condition is an address-space bound. During a sequence of steps it
can protect only the assets admitted by the caller's separation proof. -/
inductive Claim where
  | authority (heap : Heap)
  | stack (condition : Heap → Prop) (admits : Asset → Prop)
  | asset (a : Asset)

def Claim.holds (h : Heap) : Claim → Prop
  | .authority t => h = t
  | .stack test _ => test h
  | .asset a => a.holds h

def Claim.apart : Claim → Claim → Prop
  | .authority _, .authority _ | .stack .., .stack .. => False
  | .asset a, .asset b => a.apart b
  | .stack _ f, .asset a | .asset a, .stack _ f => f a
  | _, _ => True

theorem Claim.apart_symm {a b : Claim} (p : a.apart b) : b.apart a := by
  cases a <;> cases b <;> first | exact p | exact Asset.apart_symm p

/-- The compatibility flag records conflicts across a separating product.
An overlap cannot be erased by composing with a third fragment. -/
@[ext] structure Piece where
  ok : Prop
  mem : Claim → Prop

namespace Piece

def unit : Piece := ⟨True, fun _ => False⟩
def single (a : Claim) : Piece := ⟨True, (· = a)⟩
def allows (p : Piece) (c : Claim) := ∀ a, p.mem a → a.apart c
def disjoint (p q : Piece) := ∀ c, q.mem c → p.allows c
def join (p q : Piece) : Piece :=
  ⟨p.ok ∧ q.ok ∧ p.disjoint q, fun c => p.mem c ∨ q.mem c⟩

def Valid (h : Heap) (p : Piece) := p.ok ∧ ∀ c, p.mem c → c.holds h

variable {h t : Heap} {p q f : Piece} {c d : Claim}

theorem disjoint_symm (s : p.disjoint q) : q.disjoint p :=
  fun _ ha _ hb => Claim.apart_symm (s _ hb _ ha)

@[simp] theorem single_allows : (single c).allows d ↔ c.apart d := by
  simp [allows,single]

@[simp] theorem join_allows : (join p q).allows c ↔ p.allows c ∧ q.allows c := by
  simp [allows,join,or_imp,forall_and]

@[simp] theorem disjoint_single : p.disjoint (single c) ↔ p.allows c := by
  simp [disjoint,single]

@[simp] theorem single_disjoint : (single c).disjoint p ↔ p.allows c :=
  ⟨fun h => disjoint_single.mp (disjoint_symm h),fun h => disjoint_symm (disjoint_single.mpr h)⟩

@[simp] theorem join_disjoint : (join p q).disjoint f ↔ p.disjoint f ∧ q.disjoint f := by
  simp [disjoint,forall_and]

@[simp] theorem disjoint_join : f.disjoint (join p q) ↔ f.disjoint p ∧ f.disjoint q := by
  simp [disjoint,join,or_imp,forall_and]

@[simp] theorem valid_single : Valid h (single c) ↔ c.holds h := by simp [Valid,single]

@[simp] theorem valid_join :
    Valid h (join p q) ↔ Valid h p ∧ Valid h q ∧ p.disjoint q := by
  simp only [Valid,join,or_imp,forall_and]
  grind

theorem join_unit (p : Piece) : join p unit = p := by
  apply Piece.ext <;> simp [join,unit,disjoint]

theorem join_comm (p q : Piece) : join p q = join q p := by
  have eq : p.disjoint q ↔ q.disjoint p := ⟨disjoint_symm,disjoint_symm⟩
  apply Piece.ext <;> simp [join,eq,and_left_comm,or_comm]

theorem join_assoc (p q f : Piece) : join (join p q) f = join p (join q f) := by
  apply Piece.ext
  · change ((p.ok ∧ q.ok ∧ p.disjoint q) ∧ f.ok ∧ (join p q).disjoint f) =
      (p.ok ∧ (q.ok ∧ f.ok ∧ q.disjoint f) ∧ p.disjoint (join q f))
    simp only [join_disjoint,disjoint_join]
    grind
  · simp [join,or_assoc]

instance : Noel.RA Piece where
  unit := unit
  op := join
  valid p := ∃ h, Valid h p
  core _ := unit
  assoc := join_assoc
  comm := join_comm
  unit_r := join_unit
  unit_ok := ⟨.empty, trivial, by simp [unit]⟩
  valid_left := by
    rintro a b ⟨h,ab⟩
    exact ⟨h,(valid_join.mp ab).1⟩
  core_left := fun p => (join_comm _ p).trans (join_unit _)
  core_idem := fun _ => rfl
  core_mono := fun _ _ => ⟨unit,join_unit _⟩

def auth (h : Heap) := single (.authority h)

theorem valid_auth :
    Noel.RA.valid (join (auth h) p) ↔ Valid h p ∧ p.allows (.authority h) := by
  change (∃ t, Valid t (join (auth h) p)) ↔ _
  simp [auth, Claim.holds]

/-- A physical update is legal precisely when we can give the new
ownership and keep every admissible framed claim true and separate. -/
theorem update (good : Valid t q) (client : q.allows (.authority t))
    (keep : ∀ c, c.apart (.authority h) → p.allows c → c.holds h → c.holds t ∧ q.allows c) :
    Noel.Ghost.Changes (join (auth h) p) (join (auth t) q) := by
  intro rest ok
  change Noel.RA.valid (join (join (auth h) p) rest) at ok
  change Noel.RA.valid (join (join (auth t) q) rest)
  rw [join_assoc,valid_auth,valid_join,join_allows] at ok ⊢
  obtain ⟨⟨_,⟨valid,holds⟩,dis⟩,_,noAuth⟩ := ok
  have stable := fun c hc => keep c (noAuth c hc) (dis c hc) (holds c hc)
  refine ⟨⟨good,⟨valid,fun c hc => (stable c hc).1⟩,fun c hc => (stable c hc).2⟩,client,?_⟩
  intro c hc
  have ne := noAuth c hc
  cases c <;> exact ne

end Piece
end Svr.Logic.Memory
