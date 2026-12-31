import Svr.Logic.MutRef.Rules
import Svr.Spec.ReturnedView
import Svr.Logic.Program.Implementation

namespace Svr.Logic.Spatial
open Svr.Semantics.Boundary
open Svr.Semantics (Image Fields Field)
open Svr.Rust (ScalarType)
open Noel Jingle.Std
open scoped Noel.Logic
open Svr.Spec

/-- A returned reference owns the actual selected field. Its identity
is fixed before the client chooses the next operation. -/
structure SelectedField (image : Image) (ty : ScalarType) (s r : Values)
    (cells : List Int) (i : Nat) : Prop where
  bound : i < cells.length
  target : r 0 = i
  native : ty.Representable
  typed : ∀ z, cells[i]? = some z → ty.word.contains z = true
  atType : image.body.cfg.signature.ownedTypes[i]? = some ty
  executed : Execution image s r
  final : r.data.drop image.body.cfg.signature.resultWidth = cells

def HasView (image : Image) (ty : ScalarType) (s r : Values) : Prop :=
  ∃ i, SelectedField image ty s r (ownerCells image.body.cfg.signature r) i

abbrev post [Model] (n : Nat) (xs : Fields) (image : Image) (r : Values) :=
  contents n xs (r.data.drop image.body.cfg.signature.resultWidth)

namespace SelectedField
variable {image : Image} {ty : ScalarType} {s r : Values} {cells : List Int} {i : Nat}

theorem updated (h : SelectedField image ty s r cells i) (z : Int) :
    (cells.set i z)[i]? = some z ∧ ∀ j, j ≠ i → (cells.set i z)[j]? = cells[j]? := by
  refine ⟨by simp [h.bound], ?_⟩
  intro j ne
  simp [Ne.symm ne]

variable {xs : Fields} {x : Field} {n : Nat} {E : CoPset}

theorem location (h : SelectedField image ty s r cells i)
    (types : xs.map Field.type = image.body.cfg.signature.ownedTypes) :
    ∃ x, xs[i]? = some x ∧ x.type = ty := by
  have known := h.atType
  rw [← types,List.getElem?_map] at known
  exact Option.map_eq_some_iff.mp known

theorem writeRelease [Model] (h : SelectedField image ty s r cells i)
    (z : Int) (fits : ty.lo ≤ z ∧ z ≤ ty.hi)
    (types : xs.map Field.type = image.body.cfg.signature.ownedTypes) (atField : xs[i]? = some x)
    (F : SpatialProp) :
    post n xs image r ∗ₙ F ⊢ₙ twp world E (.write x z) (fun observed =>
      (Connectives.pure (Svr.Semantics.Values.get observed.observation 0 = z) ∗ₙ
        contents n xs (cells.set i z)) ∗ₙ F) := by
  obtain ⟨y,hy,typed⟩ := h.location types
  cases Option.some.inj (atField.symm.trans hy)
  rw [post,h.final]
  exact Complete.trans (BI.sep_mono_left
    (Spatial.writeRelease atField (List.getElem?_eq_getElem h.bound) z (by rw [typed]; exact fits)))
    (twp_frame world F)

theorem modifyRelease [Model] (h : SelectedField image ty s r cells i) {old : Int}
    (atIndex : cells[i]? = some old) (change : Int → Int)
    (fits : ty.lo ≤ change old ∧ change old ≤ ty.hi)
    (types : xs.map Field.type = image.body.cfg.signature.ownedTypes) (atField : xs[i]? = some x)
    (F : SpatialProp) :
    post n xs image r ∗ₙ F ⊢ₙ twp world E
      (.seq (.read x) fun before => .write x (change (Svr.Semantics.Values.get before.observation 0)))
      (fun observed => (Connectives.pure (Svr.Semantics.Values.get observed.observation 0 = change old) ∗ₙ
        contents n xs (cells.set i (change old))) ∗ₙ F) := by
  obtain ⟨y,hy,typed⟩ := h.location types
  cases Option.some.inj (atField.symm.trans hy)
  rw [post,h.final]
  exact Complete.trans (BI.sep_mono_left
    (readModifyRelease atField atIndex change (by rw [typed]; exact fits))) (twp_frame world F)

end SelectedField

theorem hasView {image : Image} {ty : ScalarType} {s r : Values}
    (run : Execution image s r) (abi : ReturnedView image.body.cfg.signature ty)
    (output : Svr.Semantics.fits r 0 image.body.cfg.signature.outputs)
    (arity : r.data.length = image.body.cfg.signature.outputs.length)
    (allowed : allowedResult image.body.cfg.signature.resultChoices (r 0)) :
    HasView image ty s r := by
  obtain ⟨i,bound,selected,atType⟩ := abi.chosen allowed
  obtain ⟨loaned,_,len,native,_⟩ := abi
  have size : i < image.body.cfg.signature.tail.length := by simpa [ownerCells] using bound
  refine ⟨i,bound,selected,native,?_,?_,run,?_⟩
  · intro z atIndex
    simp [ownerCells,size] at atIndex
    subst z
    apply native.encoded
    simpa using Memory.fits_iff.mp output _ _ atType
  · rw [Memory.outputs_eq,Svr.Rust.Signature.resultTypes,ite_eq_left loaned] at atType
    simpa [Nat.add_comm] using atType
  have width : image.body.cfg.signature.resultWidth = 1 := by
    simp [Svr.Rust.Signature.resultWidth,Svr.Rust.Signature.resultTypes,loaned]
  have cells : r.data.drop 1 = ownerCells image.body.cfg.signature r := by
    rw [len] at arity
    apply List.ext_getElem
    · simp [ownerCells,arity]
    · intro j _ hi
      simp [ownerCells,Svr.Semantics.Values.get, Nat.add_comm 1 j,
        show j+1 < r.data.length by simp [ownerCells] at hi; omega]
  rw [width,cells]

theorem returnedView {image : Image} {api : PublicSpec} {ty : ScalarType}
    (p : Provides image api) (proved : api.mode = .total) (abi : ReturnedView api.signature ty)
    (s : Values) (pre : api.contract.pre s) :
    ∃ r, Execution image s r ∧ api.contract.post s r ∧ HasView image ty s r := by
  obtain ⟨r,run,correct⟩ := p.execute proved s pre
  exact ⟨r,run,correct,hasView run (by rw [p.signature]; exact abi)
    (by rw [p.signature]; exact correct.1) (by rw [p.signature]; exact correct.2.1)
    (by rw [p.signature]; exact correct.2.2.1)⟩

run_meta Alaya.Language.audit [``hasView, ``returnedView, ``SelectedField.updated,
  ``SelectedField.location, ``Memory.lend, ``LifetimeLogic.Borrow.release, ``SelectedField.writeRelease, ``SelectedField.modifyRelease]

end Svr.Logic.Spatial
