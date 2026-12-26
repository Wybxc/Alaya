import SafeProvider
import RawProvider
import Svr.Borrow.Traces

namespace BorrowExperiment
open Svr.Borrow

def wrapper := include_str "crates/borrow/src/lib.rs"
def expected :=
  "#![deny(unsafe_op_in_unsafe_fn)]\n\nmod client;\nmod first;\n" ++
  "#[cfg(feature = \"raw\")]\nmod raw;\n#[cfg(not(feature = \"raw\"))]\nmod safe;\n\n" ++
  "pub use client::increase_max;\npub use first::first;\n" ++
  "#[cfg(feature = \"raw\")]\npub use raw::larger_mut;\n" ++
  "#[cfg(not(feature = \"raw\"))]\npub use safe::larger_mut;\n"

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

theorem first : Selector.render Selector.firstCode = Selector.firstSource ∧
    Provides (Selector.run Selector.firstCode) Svr.Borrow.first :=
  ⟨Selector.first_linked, Selector.first_correct⟩

run_meta Svr.audit [``replacement, ``framed, ``different, ``first]
#print axioms BorrowExperiment.replacement
#print axioms BorrowExperiment.framed

end BorrowExperiment
