import Svr.Logic.Types.Basic
import Svr.Logic.Typing.Ownership

/-! The typed interpretation of an addressed value contains exactly one
occurrence of its storage. The contents may themselves own allocations,
obligations, or ghost state. Projection keeps the other fields separate. -/
namespace Svr.Logic
open Svr.Semantics Svr.Rust Memory Noel Ghost Jingle.Std
open scoped Noel.Logic

variable {σ : Ghost.Signature} [InG σ HeapRole Piece]

/-- Logical order is declaration order. Physical addresses and all
padding are determined by the actual fields, including for reordered
structs. The interpretation also works for discontiguous lent fields. -/
structure TypedPlace (T : SemanticType (iProp σ)) where
  slots : Fields
  types : slots.map Field.type = T.shape

namespace TypedPlace

variable {T U : SemanticType (iProp σ)}

def owns (p : TypedPlace T) (x : T.Refinement) :=
  Memory.fields σ p.slots (T.repr x).data ∗ₙ T.own x

def ofAddress (loc : Radium.Loc) (ty : RustType) (same : ty.scalars = T.shape) :
    TypedPlace T :=
  ⟨locateFields loc ty,by simpa [locateFields,RustType.scalars,Function.comp_def] using same⟩

omit [InG σ HeapRole Piece] in
theorem width (p : TypedPlace T) (x : T.Refinement) :
    p.slots.length = (T.repr x).data.length := by
  rw [(T.repr x).width,← p.types,List.length_map]

def product (p : TypedPlace T) (q : TypedPlace U) : TypedPlace (T.product U) :=
  ⟨p.slots ++ q.slots,by rw [List.map_append,p.types,q.types]; rfl⟩

theorem product_owns (p : TypedPlace T) (q : TypedPlace U) (x : T.Refinement) (y : U.Refinement) :
    (p.product q).owns (x,y) = (p.owns x ∗ₙ q.owns y) := by
  change (Memory.fields σ (p.slots ++ q.slots) ((T.repr x).data ++ (U.repr y).data) ∗ₙ
    T.own x ∗ₙ U.own y) = _
  rw [Memory.fields_append (p.width x)]
  exact BI.sep_sep_sep_comm.to_eq

/-- The read leaves the original bytes and their value in place.
Only the extra value resources may be duplicated. -/
theorem copy (p : TypedPlace T) (ok : T.Copy) (x : T.Refinement) :
    p.owns x ⊢ₙ p.owns x ∗ₙ T.own x :=
  Complete.trans (BI.sep_mono_right (ok.copy x)) BI.sep_assoc.mpr

theorem discard (p : TypedPlace T) (ok : T.TrivialDrop) (x : T.Refinement) :
    p.owns x ⊢ₙ Memory.fields σ p.slots (T.repr x).data :=
  Complete.trans (BI.sep_mono_right (ok.discard x)) BI.sep_emp.mp

theorem inspect (p : TypedPlace T) (x : T.Refinement) (h : Radium.Heap) :
    interp σ h ∗ₙ p.owns x ⊢ₙ Connectives.pure
      (Ready h p.slots ∧ loadFields h p.slots = some (T.repr x).data) :=
  Complete.trans (BI.sep_mono_right Jingle.BI.sep_elim_left) (fields_lookup h _ _)

def scalar (σ : Ghost.Signature) (f : Field) :
    TypedPlace (SemanticType.scalar (A := iProp σ) f.type) := ⟨[f],rfl⟩

theorem scalar_owns (f : Field) (v : SemanticType.Bounded f.type) :
    (scalar σ f).owns v = Memory.field σ f v.val := by
  change (Memory.fields σ [f] [v.val] ∗ₙ Connectives.emp) = _
  rw [BI.sep_emp.to_eq,Memory.fields,Piece.fields,Piece.fields,Piece.join_unit]

theorem bounds {x : Field} {h : Radium.Heap} {v : Int} (read : x.load h = some v) :
    x.type.lo ≤ v ∧ v ≤ x.type.hi := by
  obtain ⟨_,_,decode⟩ := Option.bind_eq_some_iff.mp read
  unfold ScalarType.decode at decode
  obtain ⟨z,_,result⟩ := Option.bind_eq_some_iff.mp decode
  by_cases fits : x.type.lo ≤ z ∧ z ≤ x.type.hi
  · simp [guard,fits] at result
    exact result ▸ fits
  · simp [guard,fits] at result
    contradiction

/-- A client requests an integer. A valid field supplies the missing
range proof. This is the same interpretation for fixed fields and for
an element projected from a slice. -/
def cell (σ : Ghost.Signature) [InG σ HeapRole Piece] (f : Field) (z : Int) : iProp σ :=
  someOf fun h : f.type.lo ≤ z ∧ z ≤ f.type.hi =>
    (scalar σ f).owns (⟨z,h⟩ : SemanticType.Bounded f.type)

theorem cell_eq (f : Field) (z : Int) :
    cell σ f z = Memory.field σ f z := by
  refine Complete.antisymm (BI.exists_elim fun h => ?_) ?_
  · rw [scalar_owns]
  · have valid : Memory.field σ f z ⊢ₙ Connectives.pure (f.type.lo ≤ z ∧ z ≤ f.type.hi) := by
      refine Complete.trans (own_valid _ _) (BI.pure_mono ?_)
      rintro ⟨_,ok⟩
      exact bounds (valid_cell.mp ok).2
    refine BI.pure_elim _ valid fun h => Complete.trans ?_ (BI.exists_intro h)
    rw [scalar_owns]

end TypedPlace
end Svr.Logic
