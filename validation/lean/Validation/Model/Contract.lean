import Validation.Model.Selection
import Validation.Borrow.Interface
import Svr.Logic.View

/-! Interpret the resolved trait dictionary on the actual function result.
The selected field is fixed by the linked CFG before any caller write.
The same pair used in Field is returned by the Noel release step. -/
namespace Svr.Model.Selection
open Svr.Borrow Svr.Semantics Svr.Logic
open Svr.Logic.Spatial (HasView Model SpatialProp)
open Noel Jingle.Std
open scoped Noel.Logic

def i32 : Svr.Rust.Range := ⟨-2147483648, 2147483647⟩
def input (p : Pair) : Store := fun | 0 => p.1 | 1 => p.2 | _ => 0
def index : Side → Nat | .left => 0 | .right => 1

def selectedField (p : Pair) (i : Side) : Svr.Borrow.View where
  entry := get p i
  ends z q := word z ∧ [q.1, q.2] = [p.1, p.2].set (index i) z

theorem field {p : Pair} (validPair : valid p) (i : Side) :
    Field p i (selectedField p i) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro z hz
    cases i
    · exact ⟨(z, p.2), hz, rfl⟩
    · exact ⟨(p.1, z), hz, rfl⟩
  · rintro z q ⟨hz, eq⟩
    cases i <;> simp [index] at eq <;>
      simp [valid, Final, eq.1, eq.2, hz, validPair.1, validPair.2]

structure Delivered (image : Image) (p : Pair) (r : Store) (i : Side) : Prop where
  execution : Execution image (input p) r
  target : r 0 = index i
  relation : Field p i (selectedField p i)
  release : ∀ z q, (selectedField p i).ends z q →
    ∀ [_m : Model] (k : LifetimeLogic.Region) (E : CoPset) (F : SpatialProp),
      Spatial.post (Spatial.port k image (input p)) r ∗ₙ F ⊢ₙ
        twp Spatial.world E (.write k ⟨index i,i32⟩ z) (fun _ =>
          twp Spatial.world E (.release k ⟨index i,i32⟩) (fun observed =>
            (Connectives.pure (observed 0 = z) ∗ₙ Spatial.returned k [q.1,q.2]) ∗ₙ F))

def VerifiedView (image : Image) (policy : Svr.Spec.Selection) : Prop :=
  ∀ s, (Svr.Spec.selector i32 1 policy).contract.pre s →
    ∃ r, Execution image s r ∧ HasView image i32 policy s r

theorem delivered {image : Image} {policy} (h : VerifiedView image policy) (p : Pair)
    (hp : valid p) : ∃ r i, Delivered image p r i ∧ policy.accepts (input p) (index i) := by
  obtain ⟨r, run, n, bound, target, allowed, update⟩ :=
    h (input p) ⟨⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2, trivial⟩, trivial⟩
  have side : ∃ i, n = index i := by
    rcases (show n = 0 ∨ n = 1 by omega) with left | right
    · exact ⟨.left, left⟩
    · exact ⟨.right, right⟩
  obtain ⟨i, rfl⟩ := side
  refine ⟨r, i, ⟨run, target, field hp i, ?_⟩, allowed⟩
  rintro z q ⟨hz, cells⟩ m k E F
  rw [cells]
  exact (update z hz).2.2 k E F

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
  cases i <;> simp [Svr.Spec.Selection.accepts, index, Svr.Borrow.get] at chosen ⊢

theorem check_larger {image : Image} (h : VerifiedView image .maximum) :
    Implements .larger instances.larger image := by
  refine ⟨rfl, _, larger_meaning, ?_⟩
  intro p hp
  obtain ⟨r, i, ok, chosen⟩ := delivered h p hp
  refine ⟨r, i, ok, ?_⟩
  change p.1 ≤ get p i ∧ p.2 ≤ get p i
  cases i <;> simp [Svr.Spec.Selection.accepts, index, input, Svr.Borrow.get] at chosen ⊢ <;> omega

theorem as_larger {image : Image} (h : Implements .larger instances.larger image)
    (p : Pair) (hp : valid p) :
    ∃ r i, Delivered image p r i ∧ larger.post p (selectedField p i) := by
  obtain ⟨r, i, ok, bounds⟩ := h.call larger_meaning p hp
  refine ⟨r, i, ok, ?_, i, ok.relation⟩
  change p.1 ≤ get p i ∧ p.2 ≤ get p i at bounds
  change get p i = max p.1 p.2
  cases i <;> simp only [Svr.Borrow.get] at bounds ⊢ <;> omega

theorem wrong_instance {image : Image} (h : VerifiedView image .first) :
    ¬ Implements .larger instances.larger image := by
  intro bad
  have hp : valid (1, 2) := by simp [valid, word]
  obtain ⟨r, i, left, chosen⟩ := delivered h _ hp
  obtain ⟨t, j, right, post⟩ := as_larger bad _ hp
  have same := left.execution.runs.unique right.execution.runs
  have eq := congrArg (fun s => s 0) same
  change r 0 = t 0 at eq
  rw [left.target, right.target] at eq
  have result := post.1
  cases i <;> cases j <;>
    simp [index, selectedField, Svr.Borrow.get, maximum, Svr.Spec.Selection.accepts] at eq chosen result <;> omega

end Svr.Model.Selection
