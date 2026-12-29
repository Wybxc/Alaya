import SafeProvider
import RawProvider
import Svr.Validation.Model.Borrow
import Svr.Validation.Borrow.Traces
import Svr.Validation.Borrow.BumpProof
import Svr.Validation.Resource.Replacing

namespace BorrowExperiment
open Svr.Borrow

def wrapper := include_str "../../../examples/borrowing/src/lib.rs"
def expected :=
  "#![deny(unsafe_op_in_unsafe_fn)]\n\nmod client;\nmod first;\n" ++
  "#[cfg(feature = \"raw\")]\nmod raw;\n#[cfg(not(feature = \"raw\"))]\nmod safe;\nmod scoped;\n\n" ++
  "pub use client::increase_max;\npub use first::first;\n" ++
  "#[cfg(feature = \"raw\")]\npub use raw::larger_mut;\n" ++
  "#[cfg(not(feature = \"raw\"))]\npub use safe::larger_mut;\npub use scoped::bump_twice;\n"

def implementation (raw : Bool) := if raw then RawProvider.code else SafeProvider.code
def selectedFile (raw : Bool) := if raw then RawProvider.source else SafeProvider.source

theorem replacement (raw : Bool) :
    wrapper = expected ∧ Selector.render (implementation raw) = selectedFile raw ∧
      Client.Correct (Selector.run (implementation raw)) := by
  refine ⟨by decide +kernel, ?_⟩
  cases raw
  · exact SafeProvider.result
  · exact RawProvider.result

theorem framed (raw : Bool) (l : Layout) (k : Region) (p : Pair)
    (pre : increase.pre p) (F : Authority.Spatial) :
    Noel.OrderOps.entails (Noel.Assertion.sep (Authority.own (init k p)) F)
      (Authority.wp (init k p) (Client.execute Client.code (Selector.run (implementation raw)) l k p)
        (fun s => Noel.Assertion.sep (Authority.post (Client.Done p) s) F)) := by
  cases raw
  · exact Client.with_frame SafeProvider.provides l k p pre F
  · exact Client.with_frame RawProvider.provides l k p pre F

/-- A single deterministic client result function would overspecify the API. -/
theorem different :
    let observe := fun raw =>
      (Client.execute Client.code (Selector.run (implementation raw)) ⟨.left⟩ ⟨0,0⟩ (4,4)).map State.mem
    observe false = .ok (4,5) ∧ observe true = .ok (5,4) :=
  ⟨rfl, rfl⟩

theorem selector_contract (raw : Bool) : Provides (Selector.run (implementation raw)) larger := by
  cases raw
  · exact SafeProvider.provides
  · exact RawProvider.provides

open scoped Noel.Logic in
theorem owned_result (raw : Bool) (l : Layout) (k : Region) (p : Pair) (hp : valid p) :
    Authority.Triple (init k p) (Selector.run (implementation raw) l (init k p)) fun s =>
      ∃ i, s = loan k p i ∧ (Authority.own s ⊢ₙ Svr.Model.OwnLoan Svr.Model.selected k p i (maximum p)) :=
  Svr.Model.larger_owned (selector_contract raw) l k p hp

theorem nested (raw : Bool) :
    wrapper = expected ∧ Selector.render (implementation raw) = selectedFile raw ∧
      Bump.Correct (Selector.run (implementation raw)) :=
  ⟨(replacement raw).1, (replacement raw).2.1, Bump.correct (selector_contract raw)⟩

/-- Even for an arbitrary client block and continuation, exchanging
implementations preserves the WP seen through the selector contract. -/
theorem replace_in_block (new old : Bool) (l : Layout) (k : Region) (p : Pair)
    (limit : Int) (body : Blocks.Block) :
    Svr.Validation.Resource.Effect.Refines
      (Blocks.execute (selector_contract new) l k p limit body)
      (Blocks.execute (selector_contract old) l k p limit body) := by
  unfold Blocks.execute Commands.select
  exact Svr.Validation.Resource.Effect.Refines.bind (.provider _ _) fun _ => .refl _

open scoped Noel.Logic in
theorem nested_frame (raw : Bool) (l : Layout) (k : Region) (p : Pair) (limit : Int)
    (pre : (Bump.spec limit).pre p) (F : Authority.Spatial) :
    Authority.own (init k p) ∗ₙ F ⊢ₙ
      Svr.Validation.Resource.Effect.spatial (Blocks.execute (selector_contract raw) l k p limit Bump.code)
        (init k p) (fun x => Svr.Validation.Resource.Effect.delivered (init k p) (Bump.Done k p limit) x ∗ₙ F) :=
  (replace_in_block raw false l k p limit Bump.code).framed
    (Bump.checked (selector_contract false) l k pre) F

theorem distinct_finals :
    let observe := fun raw =>
      (Blocks.evaluate (Selector.run (implementation raw)) ⟨.left⟩ ⟨0,0⟩ (4,4) 6 Bump.code).map
        fun (v,t) => (v, t.resolved 1, t.resolved 0, t.mem)
    observe false = .ok (5,some 5,some 6,(4,6)) ∧
      observe true = .ok (5,some 5,some 6,(6,4)) :=
  ⟨rfl, rfl⟩

theorem first : Selector.render Selector.firstCode = Selector.firstSource ∧
    Provides (Selector.run Selector.firstCode) Svr.Borrow.first :=
  ⟨Selector.first_linked, Selector.first_correct⟩

run_meta Alaya.Language.audit [``replacement, ``owned_result, ``framed, ``different, ``first, ``nested, ``nested_frame,
  ``replace_in_block, ``distinct_finals]
#print axioms replace_in_block
#print axioms nested_frame
#print axioms BorrowExperiment.nested
#print axioms BorrowExperiment.replacement
#print axioms BorrowExperiment.framed

end BorrowExperiment
