import Svr.Proof.Module

/-! The program is produced by both the Rust host and the file reader.
Only its fixed IR is available here. No solver, answer files, or
registration of the proposition being proved. -/
namespace WitnessBook
open Svr.Proofs

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

run_meta do
  let result ← explicitBook {basis := Standard.profile}
    (include_str "proofs/witness/program.json") `WitnessBook.Checked
  unless result.exports.length == 5 do throwError "missing witness program"

theorem identity (p : Prop) (h : p) : p := Checked.identity p h

theorem symmetry (A : Type) (x y : A) (h : x = y) : y = x :=
  Checked.symmetry A x y h

theorem unpack (A : Type) (r : A → Prop) (h : ∃ a, r a) : ∃ a, r a :=
  Checked.unpack A r h

theorem map (A : Type) (r s : A → Prop)
    (h : ∃ a, r a) (step : ∀ a, r a → s a) : ∃ a, s a :=
  Checked.map A r s h step

theorem together (A : Type) (r s : A → Prop)
    (h : ∃ a, r a ∧ s a) : ∃ a, r a ∧ s a :=
  Checked.together A r s h

/-- Even when existence follows from a specific witness supplied by
a client, the client cannot assume that all possible results are that
witness or that the predicate determines one value. -/
theorem not_determined :
    let r : Bool → Prop := fun _ => True
    (∃ b, r b) ∧ ¬ (∀ b, r b → b = true) ∧ ¬ (∀ a b, r a → r b → a = b) := by
  intro r
  exact ⟨unpack Bool r ⟨true, trivial⟩, fun h => Bool.false_ne_true (h false trivial),
    fun h => Bool.false_ne_true (h false true trivial trivial)⟩

run_meta Svr.audit [``identity, ``symmetry, ``unpack, ``map, ``together,
  ``not_determined, ``Checked.unpack.accounted, ``Checked.map.accounted]
#print axioms unpack
#print axioms map
#print axioms Checked.together.accounted

end WitnessBook
