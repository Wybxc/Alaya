import SafeProvider
import RawProvider
import CompilerTest.Borrow
import BorrowTest.Borrow.Traces

/-! The same client theorems apply to two different linked images. All
results below are observations of the normalized CFG machine. -/
namespace BorrowExperiment
open BorrowTest.Borrow Svr.Semantics Svr.Spec
open Svr.Logic (Execution Provides)
open Svr.Logic.Spatial (FrameTheorem Total)
open CompilerTest.Model.Selection (input)
open Svr.Link (CFGCorrect)

abbrev provider (raw : Bool) :=
  if raw then RawProvider.checked.«borrowing::raw::larger_mut».image
  else SafeProvider.checked.«borrowing::safe::larger_mut».image

abbrev increment (raw : Bool) :=
  if raw then RawProvider.checked.«borrowing::client::increase_max».image
  else SafeProvider.checked.«borrowing::client::increase_max».image

abbrev scopedClient (raw : Bool) :=
  if raw then RawProvider.checked.«borrowing::scoped::bump_twice».image
  else SafeProvider.checked.«borrowing::scoped::bump_twice».image

noncomputable abbrev incrementSpec := BorrowClients.checked.«borrowing::client::increase_max».spec
noncomputable abbrev scopedSpec := BorrowClients.checked.«borrowing::scoped::bump_twice».spec

theorem owned_result (raw : Bool) (p : Pair) (hp : valid p) :
    CompilerTest.Model.OwnedResult (provider raw) p := by
  cases raw
  · exact CompilerTest.Model.larger_owned SafeProvider.verified p hp
  · exact CompilerTest.Model.larger_owned RawProvider.verified p hp

theorem first (raw : Bool) :
    let image := if raw then RawProvider.checked.«borrowing::first::first».image
                 else SafeProvider.checked.«borrowing::first::first».image
    CompilerTest.Model.Selection.Implements .first CompilerTest.Model.Selection.instances.first image ∧
    ¬ CompilerTest.Model.Selection.Implements .larger CompilerTest.Model.Selection.instances.larger image := by
  cases raw
  · exact ⟨SafeProvider.first,
      CompilerTest.Model.Selection.wrong_instance SafeProvider.firstView⟩
  · exact ⟨RawProvider.first,
      CompilerTest.Model.Selection.wrong_instance RawProvider.firstView⟩

/-- Witness the field projected in the pointer model with the index
returned by the actual raw CFG. Either physical field order is possible. -/
theorem projected_field (l : Layout) (k : Region) (p : Pair) (hp : valid p) :
    ∃ r i, CompilerTest.Model.Selection.Delivered (provider true) p r i ∧
      rawBorrow l (init k p) i = .ok (loan k p i) ∧
      ∀ ptr t, deref l (loan k p i) ptr ≠ .ok t := by
  obtain ⟨r, i, actual, _⟩ := owned_result true p hp
  refine ⟨r, i, actual, by rw [projected]; rfl, ?_⟩
  intro ptr t ok
  have bad := (deref_safe ok).2.2.2.2.2.1
  contradiction

/-- Any certified CFG, including either of these clients, can be closed
under any binding proving the same complete interface. -/
theorem replace_in_block {b : Body} {lib api} (client : CFGCorrect b lib api)
    (guarantee : api.mode = .total) (i : Image) {images} (code : i.body = b) (binding : Svr.Link.Binding i lib images)
    (room : Svr.Logic.Memory.Enough i) :
    FrameTheorem i api ∧ Total i api ∧ images.map Image.id = i.entry.imports := by
  have pair := client.bind i images code binding room
  have frame : FrameTheorem i api := Svr.Logic.Spatial.frameTheorem pair.1
  exact ⟨frame, Svr.Logic.Spatial.total frame guarantee, pair.2⟩

theorem framed (raw : Bool) : FrameTheorem (increment raw) incrementSpec := by
  cases raw
  · exact SafeProvider.checked.«borrowing::client::increase_max».framed
  · exact RawProvider.checked.«borrowing::client::increase_max».framed

theorem nested_frame (raw : Bool) : FrameTheorem (scopedClient raw) scopedSpec := by
  cases raw
  · exact SafeProvider.checked.«borrowing::scoped::bump_twice».framed
  · exact RawProvider.checked.«borrowing::scoped::bump_twice».framed

theorem replacement (raw : Bool) (s : Values) (pre : incrementSpec.contract.pre s) :
    ∃ r, Execution (increment raw) s r ∧ increase.post (s 0, s 1) (r 0, r 1) := by
  have certified : Provides (increment raw) incrementSpec := by
    cases raw
    · exact SafeProvider.checked.«borrowing::client::increase_max».provides
    · exact RawProvider.checked.«borrowing::client::increase_max».provides
  obtain ⟨r, actual, post⟩ := certified.execute rfl s pre
  refine ⟨r, actual, ?_⟩
  simp [incrementSpec, BorrowClients.checked.«borrowing::client::increase_max».spec,
    PublicSpec.contract, PublicSpec.clauses, Svr.Rust.Scalar.eval, Svr.Rust.Op.apply,
    List.filter_cons, fits, bit, Svr.Logic.get_snapshot, Svr.Rust.Signature.inputs, Svr.Rust.Signature.outputs,
    Svr.Spec.allowedResult, Svr.Rust.Signature.resultChoices, Svr.Rust.Signature.resultTypes, Svr.Rust.Signature.returnsRef, Svr.Rust.RustType.reference,
    Svr.Rust.RustType.target, Svr.Rust.RustType.pointee?, Svr.Rust.RustType.leaves,
    Svr.Rust.RustType.leavesOf, Svr.Rust.RustType.scalar?, Svr.Rust.RustType.scalars,
    Svr.Rust.ScalarType.lo, Svr.Rust.ScalarType.hi, Svr.Rust.ScalarType.word,
    Svr.Rust.ScalarType.isAddress,
    Svr.Rust.Integer.signed, Radium.IntType.min, Radium.IntType.max, Radium.IntType.modulus,
    Radium.Width.bytes, Radium.Width.log] at post
  change valid (r 0, r 1) ∧ max (r 0) (r 1) = max (s 0) (s 1) + 1
  simp only [valid, word]
  omega

def bump (limit x : Int) := if x < limit then x + 1 else x

private theorem step_value {x y limit : Int} (h : x < limit ∧ y = x + 1 ∨ limit ≤ x ∧ y = x) :
    y = bump limit x := by unfold bump; split <;> omega

theorem nested (raw : Bool) (s : Values) (pre : scopedSpec.contract.pre s) :
    let p := (s 0, s 1)
    let child := bump (s 2) (maximum p)
    let parent := bump (s 2) child
    ∃ r i, Execution (scopedClient raw) s r ∧ r 0 = child ∧ word (r 0) ∧ valid (r 1,r 2) ∧
      get p i = maximum p ∧ Final p i parent (r 1,r 2) ∧ maximum (r 1,r 2) = parent := by
  have certified : Provides (scopedClient raw) scopedSpec := by
    cases raw
    · exact SafeProvider.checked.«borrowing::scoped::bump_twice».provides
    · exact RawProvider.checked.«borrowing::scoped::bump_twice».provides
  obtain ⟨r, actual, post⟩ := certified.execute rfl s pre
  simp [scopedSpec, BorrowClients.checked.«borrowing::scoped::bump_twice».spec,
    PublicSpec.contract, PublicSpec.clauses, Svr.Rust.Scalar.eval, Svr.Rust.Op.apply,
    List.filter_cons, fits, bit, Svr.Logic.get_snapshot, Svr.Rust.Signature.inputs, Svr.Rust.Signature.outputs,
    Svr.Spec.allowedResult, Svr.Rust.Signature.resultChoices, Svr.Rust.Signature.resultTypes, Svr.Rust.Signature.returnsRef, Svr.Rust.RustType.reference,
    Svr.Rust.RustType.target, Svr.Rust.RustType.pointee?, Svr.Rust.RustType.leaves,
    Svr.Rust.RustType.leavesOf, Svr.Rust.RustType.scalar?, Svr.Rust.RustType.scalars,
    Svr.Rust.ScalarType.lo, Svr.Rust.ScalarType.hi, Svr.Rust.ScalarType.word,
    Svr.Rust.ScalarType.isAddress,
    Svr.Rust.Integer.signed, Radium.IntType.min, Radium.IntType.max, Radium.IntType.modulus,
    Radium.Width.bytes, Radium.Width.log] at post
  dsimp only [maximum]
  rcases post with ⟨bounds, _, (⟨⟨⟨ge, rest⟩, mid⟩, last⟩ | ⟨⟨⟨ge, rest⟩, mid⟩, last⟩)⟩
  · refine ⟨r, .left, actual, ?_⟩
    rw [Int.max_eq_left ge, ← step_value mid, ← step_value last]
    simp [valid, word, BorrowTest.Borrow.get, Final]
    omega
  · refine ⟨r, .right, actual, ?_⟩
    rw [Int.max_eq_right ge, ← step_value mid, ← step_value last]
    simp [valid, word, BorrowTest.Borrow.get, Final]
    omega

run_meta Alaya.Language.audit [``first, ``owned_result, ``projected_field, ``replacement, ``framed,
  ``nested, ``nested_frame, ``replace_in_block]
#print axioms nested
#print axioms replacement
#print axioms framed
end BorrowExperiment
