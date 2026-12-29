import CompilerTest.Selection
import BorrowTest.Borrow.Interface
import Svr.Logic.MutRef.View

/-! Interpret the resolved trait dictionary on the actual function result.
The selected field is fixed by the linked CFG before any caller write.
The restoration wand returns the same pair used in Field. -/
namespace CompilerTest.Model.Selection
open BorrowTest.Borrow Svr.Semantics Svr.Logic
open Svr.Logic.Spatial (HasView Model SpatialProp)
open Noel Jingle.Std
open scoped Noel.Logic

def i32 : Svr.Rust.ScalarType := ⟨⟨4,4⟩,true,.integer⟩
def input (p : Pair) : Values := ofFields [p.1,p.2]
def index : Side → Nat | .left => 0 | .right => 1

def selectedField (p : Pair) (i : Side) : BorrowTest.Borrow.View where
  entry := get p i
  ends z q := word z ∧ [q.1, q.2] = [p.1, p.2].set (index i) z

theorem field {p : Pair} (validPair : valid p) (i : Side) :
    BorrowTest.Borrow.Field p i (selectedField p i) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro z hz
    cases i
    · exact ⟨(z, p.2), hz, rfl⟩
    · exact ⟨(p.1, z), hz, rfl⟩
  · rintro z q ⟨hz, eq⟩
    cases i <;> simp [index] at eq <;>
      simp [valid, Final, eq.1, eq.2, hz, validPair.1, validPair.2]

structure Delivered (image : Image) (p : Pair) (r : Values) (i : Side) : Prop where
  execution : Execution image (input p) r
  target : r 0 = index i
  relation : BorrowTest.Borrow.Field p i (selectedField p i)
  release : ∀ z q, (selectedField p i).ends z q →
    ∀ [_m : Model] (n : Nat) (xs : Fields) (x : Svr.Semantics.Field) (E : CoPset) (F : SpatialProp),
      xs.map Svr.Semantics.Field.type = image.body.cfg.signature.ownedTypes →
      xs[index i]? = some x →
      Spatial.post n xs image r ∗ₙ F ⊢ₙ
        twp Spatial.world E (.write x z) (fun observed =>
          (Connectives.pure (Values.get observed.observation 0 = z) ∗ₙ Spatial.contents n xs [q.1,q.2]) ∗ₙ F)
  modify : ∀ change : Int → Int, word (change (get p i)) →
    ∀ [_m : Model] (n : Nat) (xs : Fields) (x : Svr.Semantics.Field) (E : CoPset) (F : SpatialProp),
      xs.map Svr.Semantics.Field.type = image.body.cfg.signature.ownedTypes →
      xs[index i]? = some x →
      Spatial.post n xs image r ∗ₙ F ⊢ₙ
        twp Spatial.world E
          (.seq (.read x) fun before => .write x (change (Values.get before.observation 0))) (fun observed =>
            (Connectives.pure (Values.get observed.observation 0 = change (get p i)) ∗ₙ
              Spatial.contents n xs ([p.1,p.2].set (index i) (change (get p i)))) ∗ₙ F)

inductive Policy where
  | first
  | maximum

def Policy.accepts (p : Pair) (i : Int) : Policy → Prop
  | .first => i = 0
  | .maximum => (i = 0 ∧ p.2 ≤ p.1) ∨ (i = 1 ∧ p.1 ≤ p.2)

def VerifiedView (image : Image) (policy : Policy) : Prop :=
  ∀ p, valid p → ∃ r, Execution image (input p) r ∧
    Svr.Spec.ownerCells image.body.cfg.signature r = [p.1, p.2] ∧
    policy.accepts p (r 0) ∧ HasView image i32 (input p) r

/-- Relate the source-level postcondition to the two-field model. -/
theorem view_of_contract {image : Image} {api : Svr.Spec.PublicSpec} {policy : Policy}
    (view : ∀ s, api.contract.pre s → ∃ r,
      Execution image s r ∧ api.contract.post s r ∧ HasView image i32 s r)
    (width : image.body.cfg.signature.tail.length = 2)
    (pre : ∀ p, valid p → api.contract.pre (input p))
    (post : ∀ p r, api.contract.post (input p) r →
      r 1 = p.1 ∧ r 2 = p.2 ∧ policy.accepts p (r 0)) : VerifiedView image policy := by
  intro p hp
  obtain ⟨r, run, result, loan⟩ := view (input p) (pre p hp)
  obtain ⟨left, right, choice⟩ := post p r result
  refine ⟨r, run, ?_, choice, loan⟩
  unfold Svr.Spec.ownerCells
  rw [width]
  change [r 1, r 2] = [p.1, p.2]
  rw [left, right]

theorem delivered {image : Image} {policy} (h : VerifiedView image policy) (p : Pair)
    (hp : valid p) : ∃ r i, Delivered image p r i ∧ policy.accepts p (index i) := by
  obtain ⟨r, run, layout, allowed, view⟩ := h p hp
  unfold HasView at view
  rw [layout] at view
  obtain ⟨n, access⟩ := view
  have bound : n < 2 := access.bound
  have target := access.target
  rw [target] at allowed
  have side : ∃ i, n = index i := by
    rcases (show n = 0 ∨ n = 1 by omega) with left | right
    · exact ⟨.left, left⟩
    · exact ⟨.right, right⟩
  obtain ⟨i, rfl⟩ := side
  refine ⟨r, i, ⟨run, target, field hp i, ?_, ?_⟩, allowed⟩
  · rintro z q ⟨hz, cells⟩ m limit xs x E F types atField
    rw [cells]
    exact access.writeRelease z hz types atField F
  · intro change fits m limit xs x E F types atField
    have selected : [p.1,p.2][index i]? = some (get p i) := by cases i <;> rfl
    exact access.modifyRelease selected change fits types atField F

def Meets (image : Image) (accepts : Accepts) : Prop :=
  ∀ p, valid p → ∃ r i, Delivered image p r i ∧ accepts p.1 p.2 (get p i)

structure Implements (s : Service) (d : Dictionary) (image : Image) : Prop where
  field : d.footprint = .fieldOf
  provided : ∃ accepts, meaning s d = some accepts ∧ Meets image accepts

theorem Implements.call {s : Service} {d : Dictionary} {image : Image} {a : Accepts}
    (verified : Implements s d image) (selected : meaning s d = some a) : Meets image a := by
  obtain ⟨b, chosen, result⟩ := verified.provided
  obtain rfl := Option.some.inj (chosen.symm.trans selected)
  exact result

theorem first_verified {image : Image} (h : VerifiedView image .first) :
    Implements .first instances.first image := by
  refine ⟨rfl, _, first_meaning, ?_⟩
  intro p hp
  obtain ⟨r, i, ok, chosen⟩ := delivered h p hp
  refine ⟨r, i, ok, ?_⟩
  cases i <;> simp [Policy.accepts, index, BorrowTest.Borrow.get] at chosen ⊢

theorem check_larger {image : Image} (h : VerifiedView image .maximum) :
    Implements .larger instances.larger image := by
  refine ⟨rfl, _, larger_meaning, ?_⟩
  intro p hp
  obtain ⟨r, i, ok, chosen⟩ := delivered h p hp
  refine ⟨r, i, ok, ?_⟩
  change p.1 ≤ get p i ∧ p.2 ≤ get p i
  cases i <;> simp [Policy.accepts, index, BorrowTest.Borrow.get] at chosen ⊢ <;> omega

theorem as_larger {image : Image} (h : Implements .larger instances.larger image)
    (p : Pair) (hp : valid p) :
    ∃ r i, Delivered image p r i ∧ larger.post p (selectedField p i) := by
  obtain ⟨r, i, ok, bounds⟩ := h.call larger_meaning p hp
  refine ⟨r, i, ok, ?_, i, ok.relation⟩
  change p.1 ≤ get p i ∧ p.2 ≤ get p i at bounds
  change get p i = max p.1 p.2
  cases i <;> simp only [BorrowTest.Borrow.get] at bounds ⊢ <;> omega

theorem wrong_instance {image : Image} (h : VerifiedView image .first) :
    ¬ Implements .larger instances.larger image := by
  intro bad
  have hp : valid (1, 2) := by simp [valid, word]
  obtain ⟨r, i, left, chosen⟩ := delivered h _ hp
  obtain ⟨t, j, right, post⟩ := as_larger bad _ hp
  have same := left.execution.runs.unique right.execution.runs
  have eq := congrArg (fun s : Values => s 0) same
  change r 0 = t 0 at eq
  rw [left.target, right.target] at eq
  have result := post.1
  cases i <;> cases j <;>
    simp [index, selectedField, BorrowTest.Borrow.get, maximum, Policy.accepts] at eq chosen result <;> omega

end CompilerTest.Model.Selection
