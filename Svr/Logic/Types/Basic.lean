import Svr.Logic.Typing.Interface
import LifetimeLogic.Loan
import Noel.Core.BI

/-! A refinement determines the words in the machine frame and the
additional resources owned by a value. The bytes holding the words belong
to a *place*. Copying a value must never duplicate that place. -/
namespace Svr.Logic
open Svr.Semantics Svr.Rust Noel
open scoped Noel.Logic

/-- A vector of mathematical observations with the arity and range of its
physical types. In particular a missing word cannot default to zero. -/
structure TypedValue (shape : List ScalarType) where
  data : List Int
  width : data.length = shape.length
  valid : fits (ofFields data) 0 shape

namespace TypedValue

variable {xs ys : List ScalarType}

def unit : TypedValue [] := ⟨[],rfl,trivial⟩

def single (t : ScalarType) (z : Int) (valid : t.lo ≤ z ∧ z ≤ t.hi) : TypedValue [t] :=
  ⟨[z],rfl,valid.1,valid.2,trivial⟩

def append (x : TypedValue xs) (y : TypedValue ys) : TypedValue (xs ++ ys) where
  data := x.data ++ y.data
  width := by simp [x.width,y.width]
  valid := by
    refine Memory.fits_iff.mpr ?_
    intro j t hj
    by_cases h : j < xs.length
    · rw [List.getElem?_append_left h] at hj
      have lt := x.width.symm ▸ h
      simpa [Values.get,ofFields,List.getElem?_append_left lt] using Memory.fits_iff.mp x.valid j t hj
    · have le := Nat.le_of_not_gt h
      rw [List.getElem?_append_right le] at hj
      have bound : x.data.length ≤ j := x.width.symm ▸ le
      simpa [Values.get,ofFields,List.getElem?_append_right bound,x.width] using
        Memory.fits_iff.mp y.valid _ _ hj

def select {ids : List Nat} (x : TypedValue xs) (sel : Memory.Selects xs ids ys) :
    TypedValue ys :=
  ⟨ids.map (ofFields x.data).get,by simpa using sel.1.symm,sel.fits x.valid⟩

end TypedValue

/-- The shared interpretation is indexed by the actual loan. It can
be duplicated but need not imply ownership. A destructor is a program
obligation, independent of affine weakening in the assertion logic. -/
structure SemanticType (A : Type) [BI A] where
  Refinement : Type
  shape : List ScalarType
  repr : Refinement → TypedValue shape
  own : Refinement → A
  shared : LifetimeLogic.Token → Refinement → A
  lifetimes : Refinement → List LifetimeLogic.Token
  needsDrop : Refinement → Prop
  duplicate : ∀ k x, shared k x ⊢ₙ shared k x ∗ₙ shared k x

namespace SemanticType
variable {A : Type} [BI A]

structure TrivialDrop (T : SemanticType A) : Prop where
  noDestructor : ∀ x, ¬T.needsDrop x
  discard : ∀ x, T.own x ⊢ₙ Connectives.emp

structure Copy (T : SemanticType A) : Prop extends TrivialDrop T where
  copy : ∀ x, T.own x ⊢ₙ T.own x ∗ₙ T.own x

/-- No additional resources are needed to own these words. Their storage
is still exclusive. This is the default interpretation for the flat ABI. -/
def plain (R : Type) (ts : List ScalarType) (encode : R → TypedValue ts) : SemanticType A where
  Refinement := R
  shape := ts
  repr := encode
  own _ := Connectives.emp
  shared _ _ := Connectives.emp
  lifetimes _ := []
  needsDrop _ := False
  duplicate _ _ := BI.emp_sep.mpr

theorem copy_plain {R ts} (encode : R → TypedValue ts) :
    Copy (plain (A := A) R ts encode) :=
  ⟨⟨fun _ h => h,fun _ => Complete.refl⟩,fun _ => BI.emp_sep.mpr⟩

def flat (ts : List ScalarType) : SemanticType A := plain (TypedValue ts) ts id

abbrev Bounded (t : ScalarType) := {z : Int // t.lo ≤ z ∧ z ≤ t.hi}

def scalar (t : ScalarType) : SemanticType A :=
  plain (Bounded t) [t] fun z => .single t z.val z.property

def boolean : SemanticType A :=
  plain Bool [⟨⟨1,1⟩,false,.boolean⟩] fun b =>
    .single _ (if b then 1 else 0) (by cases b <;> decide)

def product (T U : SemanticType A) : SemanticType A where
  Refinement := T.Refinement × U.Refinement
  shape := T.shape ++ U.shape
  repr x := (T.repr x.1).append (U.repr x.2)
  own x := T.own x.1 ∗ₙ U.own x.2
  shared k x := T.shared k x.1 ∗ₙ U.shared k x.2
  lifetimes x := T.lifetimes x.1 ++ U.lifetimes x.2
  needsDrop x := T.needsDrop x.1 ∨ U.needsDrop x.2
  duplicate k x := Complete.trans (BI.sep_mono (T.duplicate k x.1) (U.duplicate k x.2))
    BI.sep_sep_sep_comm.mp

theorem TrivialDrop.product {T U : SemanticType A} (l : T.TrivialDrop) (r : U.TrivialDrop) :
    (T.product U).TrivialDrop :=
  ⟨fun _ h => h.elim (l.noDestructor _) (r.noDestructor _),
   fun _ => Complete.trans (BI.sep_mono (l.discard _) (r.discard _)) BI.emp_sep.mp⟩

theorem Copy.product {T U : SemanticType A} (l : T.Copy) (r : U.Copy) :
    (T.product U).Copy :=
  ⟨l.toTrivialDrop.product r.toTrivialDrop,fun _ =>
    Complete.trans (BI.sep_mono (l.copy _) (r.copy _)) BI.sep_sep_sep_comm.mp⟩

/-- An array retains a distinct obligation for every element. -/
def array (T : SemanticType A) : Nat → SemanticType A
  | 0 => plain Unit [] (fun _ => .unit)
  | n+1 => T.product (T.array n)

theorem Copy.array {T : SemanticType A} (h : T.Copy) (n : Nat) : (T.array n).Copy := by
  induction n with
  | zero => exact copy_plain (R := Unit) (fun _ => TypedValue.unit)
  | succ _ ih => exact h.product ih

end SemanticType
end Svr.Logic
