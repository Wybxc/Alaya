import CompilerTest.Registry
import BorrowTest.Borrow.Pointer
import CompilerTest.Contract

/-! An exclusive loan has one live authority and a relation on its possible
completions. Only a sealed execution supplies a particular final value. -/
namespace CompilerTest.Model
open BorrowTest.Borrow BorrowTest.Borrow.Authority Noel
open scoped Noel.Logic

structure Loan (α : Type) where
  entry : α
  onRelease : α

def OwnWord (r : Registry) (x : Int32) (z : Int) : Prop :=
  r.word = ⟨.int, .integer, .value⟩ ∧ x.toInt = z

def OwnPair (r : Registry) (v : Int32 × Int32) (p : Pair) : Prop :=
  r.pair = ⟨.pair .int .int, .product, .value⟩ ∧ OwnWord r v.1 p.1 ∧ OwnWord r v.2 p.2

theorem word_iff (z : Int) : word z ↔ ∃ x, OwnWord selected x z := by
  constructor
  · intro hz
    unfold word at hz
    exact ⟨.ofInt z, rfl, Int32.toInt_ofInt_of_le (by omega) (by omega)⟩
  · rintro ⟨x, _, rfl⟩
    have lo := x.le_toInt
    have hi := x.toInt_lt
    unfold word
    omega

theorem pair_iff (p : Pair) : valid p ↔ ∃ v, OwnPair selected v p := by
  rw [valid, word_iff, word_iff]
  constructor
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨(x, y), rfl, hx, hy⟩
  · rintro ⟨v, _, hx, hy⟩
    exact ⟨⟨_, hx⟩, ⟨_, hy⟩⟩

def Registry.borrowing (r : Registry) : Prop :=
  r.fieldLoan = ⟨.loan .int, .loan, .exclusive⟩ ∧ r.pairLoan = ⟨.loan (.pair .int .int), .loan, .exclusive⟩

/-- During a reborrow the parent and the field share one authority.
A final value is deliberately absent from this assertion. -/
def OwnLoan (r : Registry) (k : Region) (p : Pair) (i : Side) (entry : Int) : Spatial :=
  post (fun _ => r.borrowing ∧ (∃ v, OwnPair r v p) ∧ entry = get p i) (loan k p i)

/-- A completed model refers to the field and parent of the same execution. -/
structure Released (k : Region) (i : Side) (t : State) (field : Loan Int) (parent : Loan Pair) : Prop where
  entered : field.entry = get parent.entry i
  reached : Future (loan k parent.entry i) t
  sealed : t.phase = .sealed
  resolved : resolvedAs k field.onRelease parent.onRelease (valuation t)

variable {k : Region} {p : Pair} {i : Side} {entry : Int} {t : State}

theorem live (h : valid p) : own (loan k p i) ⊢ₙ OwnLoan selected k p i (get p i) :=
  fun _ resource => ⟨resource, ⟨rfl, rfl⟩, (pair_iff _).mp h, rfl⟩

theorem loan_valid {r : Good Resource} (h : (OwnLoan selected k p i entry).holds r) :
    valid p :=
  (pair_iff p).mpr h.2.2.1

theorem exclusive_loan {k' : Region} {p' : Pair} {i' : Side} {entry' : Int}
    (eq : k.allocation = k'.allocation) (r : Good Resource) :
    ¬ (OwnLoan selected k p i entry ∗ₙ OwnLoan selected k' p' i' entry').holds r := by
  rintro ⟨a, b, combined, x, y⟩
  exact exclusive (s := loan k p i) (t := loan k' p' i') eq r ⟨a, b, combined, x.1, y.1⟩

theorem release_sound {r : Good Resource} {z : Int} {q : Pair}
    (h : (OwnLoan selected k p i entry).holds r)
    (done : Released k i t ⟨entry, z⟩ ⟨p, q⟩) :
    entry = get p i ∧ word z ∧ valid q ∧ Final p i z q :=
  ⟨h.2.2.2, (field_verified (k := k) (i := i) (loan_valid h)).2.2 _ _
    ⟨t, done.reached, done.sealed, done.resolved⟩⟩

/-- Each actual sealed execution supplies both components, even after an
arbitrary chain of nested reborrows. -/
theorem release_actual {r : Good Resource} (h : (OwnLoan selected k p i entry).holds r)
    (future : Future (loan k p i) t) (done : t.phase = .sealed) :
    Released k i t ⟨entry, get t.mem i⟩ ⟨p, t.mem⟩ := by
  have inv := (begins k p i (loan_valid h)).future future
  have closed := inv.lifecycle
  simp only [Lifecycle, done] at closed
  exact ⟨h.2.2.2, future, done, by simp [resolvedAs, valuation, done, inv.identity, closed]⟩

theorem release_unique {field field' : Loan Int} {parent parent' : Loan Pair}
    (a : Released k i t field parent) (b : Released k i t field' parent') :
    field.onRelease = field'.onRelease ∧ parent.onRelease = parent'.onRelease :=
  unique_final a.resolved b.resolved

/-- A legal client can choose *any* representable write after it receives the
reference. The same initial resource therefore cannot predict its final value. -/
theorem possible {r : Good Resource} (h : (OwnLoan selected k p i entry).holds r)
    (z : Int) (hz : word z) :
    ∃ t q, Released k i t ⟨entry, z⟩ ⟨p, q⟩ := by
  obtain ⟨q, t, future, done, final⟩ :=
    (field_verified (k := k) (i := i) (loan_valid h)).2.1 z hz
  exact ⟨t, q, h.2.2.2, future, done, final⟩

theorem no_fixed_final {r : Good Resource} (h : (OwnLoan selected k p i entry).holds r) :
    ¬ ∃ fixed : Int, ∀ t z q, Released k i t ⟨entry, z⟩ ⟨p, q⟩ → z = fixed := by
  rintro ⟨fixed, predicted⟩
  obtain ⟨t, q, zero⟩ := possible h 0 (by unfold word; decide)
  obtain ⟨u, w, one⟩ := possible h 1 (by unfold word; decide)
  exact (by decide : (0 : Int) ≠ 1) ((predicted t 0 q zero).trans (predicted u 1 w one).symm)

/-- The selected field and physical write/release capability come from
the linked CFG. Every permitted final pair has a concrete Int32 model. -/
def OwnedResult (image : Svr.Semantics.Image) (p : Pair) : Prop :=
  ∃ r i, Selection.Delivered image p r i ∧ get p i = maximum p ∧
    (∃ v, OwnPair selected v p) ∧
    ∀ z, word z → ∃ q v, (Selection.selectedField p i).ends z q ∧
      Final p i z q ∧ OwnPair selected v q

theorem larger_owned {image : Svr.Semantics.Image}
    (verified : Selection.Implements .larger Selection.instances.larger image)
    (p : Pair) (hp : valid p) : OwnedResult image p := by
  obtain ⟨r, i, actual, ok⟩ := Selection.as_larger verified p hp
  refine ⟨r, i, actual, ok.1, (pair_iff p).mp hp, ?_⟩
  intro z hz
  obtain ⟨q, ends⟩ := actual.relation.2.1 z hz
  obtain ⟨_, validFinal, fields⟩ := actual.relation.2.2 z q ends
  obtain ⟨v, ownFinal⟩ := (pair_iff q).mp validFinal
  exact ⟨q, v, ends, fields, ownFinal⟩

end CompilerTest.Model
