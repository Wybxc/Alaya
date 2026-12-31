import Svr.Semantics.State
import LifetimeLogic.Soundness

/-! Initialization and authority are independent. A loan does not erase
the stored value. A move does not release a loan. Both views are computed
from the actual control and the audited permission ledger. -/
namespace Svr.Logic
open Svr.Semantics Svr.Rust LifetimeLogic

inductive Initialization where
  | empty
  | «partial»
  | full
  deriving DecidableEq, Repr

inductive AccessRight where
  | exclusive
  | readOnly
  | suspended
  deriving DecidableEq, Repr

structure LocationType where
  span : Span
  init : Initialization
  right : AccessRight
  deriving DecidableEq, Repr

namespace LocationType

def fields (p : Span) := List.range' p.base p.width

theorem mem_fields {i : Nat} {p : Span} : i ∈ fields p ↔ p.base ≤ i ∧ i < p.base + p.width := by
  simp [fields]

def Full (m : Storage) (p : Span) : Prop := ∀ i ∈ fields p, i ∈ m.initialized
def Empty (m : Storage) (p : Span) : Prop := ∀ i ∈ fields p, i ∉ m.initialized

instance (m p) : Decidable (Full m p) := by unfold Full; infer_instance
instance (m p) : Decidable (Empty m p) := by unfold Empty; infer_instance

def initialization (m : Storage) (p : Span) : Initialization :=
  if Full m p then .full else if Empty m p then .empty else .partial

def rights (ps : Permissions) (v : View) (p : Span) : AccessRight :=
  let available := fun shared => (Operation.apply ps
    (.access shared v.holder v.offset p)).toOption.isSome
  if available false then .exclusive else if available true then .readOnly else .suspended

def ofLocated (c : Control) (ps : Permissions) (x : Located) : LocationType :=
  let p : Span := ⟨x.base,x.type.scalars.length⟩
  ⟨p,initialization c.storage p,rights ps x.view p⟩

variable {m : Storage} {p q : Span} {ps : Permissions} {v : View}

theorem full_iff : initialization m p = .full ↔ Full m p := by
  unfold initialization
  split <;> simp_all
  split <;> simp

theorem check_iff : m.check p.base p.width = .ok () ↔ Full m p := by
  unfold Storage.check
  cases found : (List.range p.width).find? (fun i => !m.initialized.contains (p.base+i)) with
  | none =>
    simp [List.find?_eq_none] at found
    refine iff_of_true rfl ?_
    intro i hi
    obtain ⟨lo,up⟩ := mem_fields.mp hi
    simpa [Nat.add_sub_of_le lo] using found (i-p.base) (by omega)
  | some i =>
    have inside := List.mem_range.mp (List.mem_of_find?_eq_some found)
    have missing : p.base+i ∉ m.initialized := by simpa using List.find?_some found
    exact iff_of_false (by intro h; cases h)
      (fun ok => missing (ok _ (mem_fields.mpr (by omega))))

theorem moved (m : Storage) (p : Span) : Empty (m.taken p.base p.width) p := by
  intro i hi
  obtain ⟨lo,up⟩ := mem_fields.mp hi
  rw [Storage.mem_taken]
  omega

theorem sibling (apart : p.overlaps q = false) (ok : Full m q) :
    Full (m.taken p.base p.width) q := by
  intro i hi
  refine (Storage.mem_taken ..).mpr ⟨ok i hi,?_⟩
  obtain ⟨lo,up⟩ := mem_fields.mp hi
  simp [Span.overlaps] at apart
  omega

theorem hole (inside : p.base ∈ fields q) (positive : p.width > 0) :
    ¬Full (m.taken p.base p.width) q := by
  intro ok
  exact moved m p _ (mem_fields.mpr (by omega)) (ok _ inside)

theorem putBack {size : Nat} (bound : q.base + q.width ≤ size) (ok : Full m q) :
    Full ((m.taken p.base p.width).written size p.base p.width) q := by
  intro i hi
  have prior := ok i hi
  obtain ⟨lo,up⟩ := mem_fields.mp hi
  rw [Storage.mem_written,Storage.mem_taken]
  refine ⟨by omega,?_⟩
  by_cases changed : p.base ≤ i ∧ i < p.base+p.width
  · exact Or.inl changed
  · exact Or.inr ⟨prior,by omega⟩

theorem exclusive (ok : rights ps v p = .exclusive) :
    Legal ps (.access false v.holder v.offset p) ps := by
  simp only [rights] at ok
  split at ok
  · rename_i access
    cases eq : Operation.apply ps (.access false v.holder v.offset p) with
    | error => simp [eq,Except.toOption] at access
    | ok next =>
      have proof := apply_sound eq
      cases proof with
      | access h => exact .access h
  · split at ok <;> contradiction

end LocationType
end Svr.Logic
