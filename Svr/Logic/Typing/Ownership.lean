import Svr.Logic.Memory.PointsTo
import Svr.Logic.Typing.Entry

/-! Default ownership for a typed interface. Each leaf has its own
footprint. Types restrict which physical bytes represent an observation.
Padding and unrelated fields remain available to the surrounding frame. -/
namespace Svr.Logic.Memory
open Svr.Semantics Radium
open Noel Ghost
open scoped Noel.Logic

def typed (x : Field) (z : Int) : Asset :=
  .bytes x.region fun v => x.type.Representable ∧ x.type.decode v = some z

def Piece.cell (x : Field) (z : Int) := single (.asset (typed x z))

def Piece.fields : Fields → List Int → Piece
  | [], [] => unit
  | x :: xs, z :: zs => (cell x z).join (fields xs zs)
  | _, _ => ⟨False, fun _ => False⟩

def Outside (xs : Fields) : Asset → Prop
  | .bytes a _ => ∀ x ∈ xs, x.region.Apart a
  | .allocation i .. => ∀ x ∈ xs, x.region.layout.size = 0 → x.region.loc.provenance ≠ .alloc i

variable {h t : Radium.Heap} {xs ys : Fields} {x : Field} {z : Int} {zs ws : List Int}
  {σ : Signature} [InG σ HeapRole Piece]

theorem Outside.smaller {a : Asset} (free : Outside xs a) (sub : ys ⊆ xs) : Outside ys a := by
  cases a with
  | bytes => exact fun y hy => free y (sub hy)
  | allocation => exact fun y hy => free y (sub hy)

theorem Keeps.asset (kept : Keeps h t xs) (same : t.active = h.active)
    {a : Asset} (free : Outside xs a) (ok : a.holds h) : a.holds t := by
  cases a with
  | allocation => simpa only [Asset.holds,same] using ok
  | bytes =>
    obtain ⟨v,p,q⟩ := ok
    exact ⟨v,kept p free,q⟩

theorem valid_cell : Piece.Valid h (.cell x z) ↔ Available h x ∧ x.load h = some z := by
  rw [Piece.cell,Piece.valid_single]
  constructor
  · rintro ⟨v,hv,rep,dec⟩
    exact ⟨⟨rep,v,hv⟩,by simp [Field.load,hv.read,dec]⟩
  · rintro ⟨⟨rep,v,hv⟩,load⟩
    exact ⟨v,hv,rep,by simpa [Field.load,hv.read] using load⟩

theorem fields_allow (len : xs.length = zs.length) (a : Asset) :
    (Piece.fields xs zs).allows (.asset a) ↔ Outside xs a := by
  induction xs generalizing zs with
  | nil =>
    have : zs = [] := by simpa using len.symm
    subst zs
    cases a <;> simp [Piece.fields,Piece.allows,Piece.unit,Outside]
  | cons x xs ih =>
    cases zs with
    | nil => simp at len
    | cons z zs =>
      rw [Piece.fields,Piece.join_allows,Piece.cell,Piece.single_allows,ih (by simpa using len)]
      cases a <;> simp [Claim.apart,typed,Asset.apart,Outside]

theorem fields_allow_authority :
    (Piece.fields xs zs).allows (.authority h) := by
  induction xs generalizing zs with
  | nil => cases zs <;> simp [Piece.allows,Piece.fields,Piece.unit]
  | cons x xs ih =>
    cases zs with
    | nil => simp [Piece.allows,Piece.fields]
    | cons => exact Piece.join_allows.mpr ⟨Piece.single_allows.mpr trivial,ih⟩

theorem valid_fields :
    Piece.Valid h (.fields xs zs) ↔ Ready h xs ∧ loadFields h xs = some zs := by
  induction xs generalizing zs with
  | nil =>
    cases zs <;> simp [Piece.fields,Piece.unit,Piece.Valid,Ready.nil,loadFields]
  | cons x xs ih =>
    cases zs with
    | nil =>
      simp [Piece.fields,Piece.Valid,loadFields,List.mapM_cons]
      cases x.load h <;> simp
      cases xs.mapM (fun a => a.load h) <;> simp
    | cons z zs =>
      rw [Piece.fields,Piece.valid_join,valid_cell,ih,ready_cons]
      have eq : loadFields h (x :: xs) = some (z :: zs) ↔
          x.load h = some z ∧ loadFields h xs = some zs := by
        simp only [loadFields,List.mapM_cons]
        cases x.load h <;> cases xs.mapM (fun a => a.load h) <;> simp
      rw [eq]
      have apart (ls : loadFields h xs = some zs) :
          (Piece.cell x z).disjoint (.fields xs zs) ↔ ∀ y ∈ xs, Apart x y := by
        rw [Piece.cell,Piece.single_disjoint,fields_allow (traverse.mp ls).1.symm]
        exact ⟨fun d y hy => Region.Apart.symm (d y hy),fun d y hy => Region.Apart.symm (d y hy)⟩
      exact ⟨fun ⟨⟨a,r⟩,⟨b,l⟩,d⟩ => ⟨⟨a,b,(apart l).mp d⟩,r,l⟩,
        fun ⟨⟨a,b,d⟩,r,l⟩ => ⟨⟨a,r⟩,⟨b,l⟩,(apart l).mpr d⟩⟩

theorem Piece.fields_append (len : xs.length = zs.length) :
    fields (xs ++ ys) (zs ++ ws) = (fields xs zs).join (fields ys ws) := by
  induction xs generalizing zs with
  | nil =>
    have : zs = [] := by simpa using len.symm
    subst zs
    simp [fields,join_comm unit,join_unit]
  | cons x xs ih =>
    cases zs with
    | nil => simp at len
    | cons z zs => simp only [List.cons_append,fields,ih (by simpa using len),join_assoc]

abbrev fields (σ : Signature) [InG σ HeapRole Piece] (xs : Fields) (zs : List Int) :=
  owns σ (.fields xs zs)

abbrev field (σ : Signature) [InG σ HeapRole Piece] (x : Field) (z : Int) :=
  owns σ (.cell x z)

theorem fields_append (len : xs.length = zs.length) :
    fields σ (xs ++ ys) (zs ++ ws) = (fields σ xs zs ∗ₙ fields σ ys ws) := by
  rw [fields,fields,fields,owns_join,Piece.fields_append len]

theorem fields_cons :
    fields σ (x :: xs) (z :: zs) = (field σ x z ∗ₙ fields σ xs zs) := by
  rw [field,fields,fields,owns_join,Piece.fields]

theorem fields_lookup (h : Radium.Heap) (xs : Fields) (zs : List Int) :
    interp σ h ∗ₙ fields σ xs zs ⊢ₙ Connectives.pure (Ready h xs ∧ loadFields h xs = some zs) :=
  Complete.trans (lookup h _) (BI.pure_mono valid_fields.mp)

end Svr.Logic.Memory
