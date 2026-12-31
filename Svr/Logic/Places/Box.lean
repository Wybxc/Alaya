import Svr.Logic.Places.Ownership

/-! A box carries a location and the refinement of its contents. A move
transports the allocation ticket and the addressed contents together.
The stack cell storing the pointer is owned separately. -/
namespace Svr.Logic
open Svr.Semantics Svr.Rust Memory Noel Ghost Jingle.Std
open scoped Noel.Logic

structure HeapAddress where
  id : Nat
  base : Int
  positive : 0 < base
  addressable : base < Radium.Handle.radix
  finiteId : (id : Int) < Radium.Handle.radix

namespace HeapAddress

def loc (p : HeapAddress) : Radium.Loc := ⟨.alloc p.id,p.base⟩
def key (p : HeapAddress) := Radium.Handle.observe p.loc

@[simp] theorem location (p : HeapAddress) : Radium.Handle.location p.key = p.loc :=
  Radium.Handle.location_observe p.positive p.addressable

theorem fits (p : HeapAddress) (nullable : Bool) :
    (ScalarType.address nullable).lo ≤ p.key ∧ p.key ≤ (ScalarType.address nullable).hi := by
  have h := p.positive
  have a := p.addressable
  have n := p.finiteId
  simp only [key,loc,Radium.Handle.observe,Radium.Handle.radix] at *
  cases nullable
  · change 1 ≤ _ ∧ _ ≤ 340282366920938463463374607431768211455
    omega
  · change 0 ≤ _ ∧ _ ≤ 340282366920938463463374607431768211455
    omega

theorem nonzero (p : HeapAddress) : p.key ≠ 0 :=
  Int.ne_of_gt (p.fits false).1

end HeapAddress

namespace SemanticType

variable {σ : Ghost.Signature} [InG σ HeapRole Piece] (T : SemanticType (iProp σ))
  (ty : RustType) (same : ty.scalars = T.shape)

def boxOwn (p : HeapAddress) (x : T.Refinement) :=
  allocation σ p.id p.base ty.layout.size .heap ∗ₙ
    (TypedPlace.ofAddress (T := T) p.loc ty same).owns x

def boxed : SemanticType (iProp σ) where
  Refinement := HeapAddress × T.Refinement
  shape := [.address false]
  repr x := .single _ x.1.key (x.1.fits false)
  own x := boxOwn T ty same x.1 x.2
  shared k x := T.shared k x.2
  lifetimes x := T.lifetimes x.2
  needsDrop _ := True
  duplicate k x := T.duplicate k x.2

def optionalBox : SemanticType (iProp σ) where
  Refinement := Option (HeapAddress × T.Refinement)
  shape := [.address true]
  repr
    | none => .single _ 0 (by decide)
    | some (p,_) => .single _ p.key (p.fits true)
  own x := x.elim Connectives.emp fun (p,a) => boxOwn T ty same p a
  shared k x := x.elim Connectives.emp fun (_,a) => T.shared k a
  lifetimes x := x.elim [] fun (_,a) => T.lifetimes a
  needsDrop x := x.isSome
  duplicate k x := by
    cases x with
    | none => exact BI.emp_sep.mpr
    | some x => exact T.duplicate k x.2

theorem box_distinct (p q : HeapAddress) (x y : T.Refinement) :
    boxOwn T ty same p x ∗ₙ boxOwn T ty same q y ⊢ₙ Connectives.pure (p.id ≠ q.id) :=
  Complete.trans BI.sep_sep_sep_comm.mp (Complete.trans Jingle.BI.sep_elim_left
    (allocation_distinct _ _ _ _ _ _ _ _))

theorem option_some (p : HeapAddress) (x : T.Refinement) :
    (optionalBox T ty same).own (some (p,x)) = (boxed T ty same).own (p,x) := rfl

theorem box_needs_drop (p : HeapAddress) (x : T.Refinement) :
    ¬ (optionalBox T ty same).TrivialDrop :=
  fun d => d.noDestructor (some (p,x)) rfl

end SemanticType
end Svr.Logic
