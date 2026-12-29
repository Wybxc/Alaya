import Svr.Logic.Memory.Interpretation

/-! Spatial assertions over the authoritative physical heap. A cell is a
range of bytes at a provenance-bearing address. No logical name for a
whole Rust value is required to separate two of its fields. -/
namespace Svr.Logic.Memory
open Svr.Semantics Radium
open Noel Ghost Connectives
open scoped Noel.Logic

inductive HeapRole
def heapName : Ghost.Name HeapRole := ⟨0⟩

variable {σ : Signature} [InG σ HeapRole Piece]

abbrev owns (σ : Signature) [InG σ HeapRole Piece] (p : Piece) : iProp σ :=
  Ghost.own heapName p

abbrev interp (σ : Signature) [InG σ HeapRole Piece] (h : Radium.Heap) :=
  owns σ (.auth h)

abbrev asset (σ : Signature) [InG σ HeapRole Piece] (a : Asset) :=
  owns σ (.single (.asset a))

abbrev pointsTo (σ : Signature) [InG σ HeapRole Piece] (a : Region) (v : Value) :=
  asset σ (.bytes a (· = v))

abbrev allocation (σ : Signature) [InG σ HeapRole Piece] (id : Nat) (base : Int)
    (size : Nat) (kind : Kind) :=
  asset σ (.allocation id base size kind)

abbrev initialized (σ : Signature) [InG σ HeapRole Piece] (a : Region) :=
  asset σ (.bytes a fun v => ∀ b ∈ v, b ≠ .poison)

variable {p q : Piece} {a b : Asset} {h t : Radium.Heap}

theorem owns_join : (owns σ p ∗ₙ owns σ q) = owns σ (p.join q) := own_op _ _ _

theorem lookup (h : Radium.Heap) (p : Piece) :
    interp σ h ∗ₙ owns σ p ⊢ₙ Connectives.pure (Piece.Valid h p) := by
  rw [interp,owns_join]
  exact Complete.trans (own_valid _ _) (BI.pure_mono fun v => (Piece.valid_auth.mp v).1)

theorem update (change : Ghost.Changes ((Piece.auth h).join p) ((Piece.auth t).join q)) :
    interp σ h ∗ₙ owns σ p ⊢ₙ BasicUpdate.upd (interp σ t ∗ₙ owns σ q) := by
  rw [interp,interp,owns_join,owns_join]
  exact own_update _ change

theorem separate (a b : Asset) : asset σ a ∗ₙ asset σ b ⊢ₙ Connectives.pure (a.apart b) := by
  rw [asset,asset,owns_join]
  refine Complete.trans (own_valid _ _) (BI.pure_mono ?_)
  rintro ⟨_,ok⟩
  exact (Piece.valid_join.mp ok).2.2 _ rfl _ rfl

theorem pointsTo_apart (x y : Region) (v w : Value) :
    pointsTo σ x v ∗ₙ pointsTo σ y w ⊢ₙ Connectives.pure (x.Apart y) :=
  separate _ _

theorem pointsTo_exclusive {x : Region} (pos : 0 < x.layout.size) (v w : Value) :
    pointsTo σ x v ∗ₙ pointsTo σ x w ⊢ₙ Connectives.pure False := by
  refine Complete.trans (pointsTo_apart _ _ _ _) (BI.pure_mono ?_)
  simp [Region.Apart]
  omega

theorem allocation_distinct (i j : Nat) (x y : Int) (s n : Nat) (k l : Kind) :
    allocation σ i x s k ∗ₙ allocation σ j y n l ⊢ₙ Connectives.pure (i ≠ j) :=
  separate _ _

theorem pointsTo_lookup (h : Radium.Heap) (r : Region) (v : Value) :
    interp σ h ∗ₙ pointsTo σ r v ⊢ₙ Connectives.pure (At h r v) := by
  refine Complete.trans (lookup h _) (BI.pure_mono ?_)
  rintro valid
  obtain ⟨_,atX,rfl⟩ := Piece.valid_single.mp valid
  exact atX

theorem allocation_lookup (h : Radium.Heap) (i : Nat) (x : Int) (n : Nat) (k : Kind) :
    interp σ h ∗ₙ allocation σ i x n k ⊢ₙ Connectives.pure (h.active i = some (x,n,k)) :=
  Complete.trans (lookup h _) (BI.pure_mono Piece.valid_single.mp)

end Svr.Logic.Memory
