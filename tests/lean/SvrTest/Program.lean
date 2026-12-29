import Svr.Spec.Contract
import Alaya.Logic
import Svr.Spec.Predicate
import Alaya.Language.Audit

namespace SvrTest.Program
open Svr.Spec

-- A native constant with the right type can still implement the wrong
-- order. The model in the library must determine the contract's meaning.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
run_meta do
  let basis := Alaya.Language.Standard.profile
  let d : Alaya.SpecFn := {
    id := "Self.le", args := [.con "Int", .con "Int"], result := .prop
    body := .app (.app (.const "Int.le") (.var 1)) (.var 0) }
  let p := Svr.Spec.Clause.predicate ⟨[], d⟩ [.slot 0, .slot 1]
  let _ ← Svr.Spec.Clause.bind basis `SvrTest.Program.right [p]
  let entries := basis.env.base.entries.map fun e =>
    if e.decl.id == "Int.le" then ⟨{e.decl with native := some "Int.lt"}, e.value⟩ else e
  let wrong := {basis with env := {basis.env with base := ⟨entries⟩}}
  let accepted ← try
    let _ ← Svr.Spec.Clause.bind wrong `SvrTest.Program.wrong [p]
    pure true
  catch _ => pure false
  if accepted then throwError "accepted a different native order in a contract"

-- Only the public relation is available to the client.
private def anyBool : Contract Unit Bool := ⟨fun _ => True, fun _ _ => True⟩
private def needsTrue : Contract Bool Unit := ⟨(· = true), fun _ _ => True⟩

example : anyBool.Valid := fun _ _ => ⟨true, trivial⟩
example : ¬ anyBool.call () (· = true) :=
  fun h => Bool.false_ne_true (h.2 false trivial)

-- A valid intermediate result can violate the next precondition.
example : ¬ (anyBool.andThen needsTrue).pre () :=
  fun h => Bool.false_ne_true (h.2 false trivial)

-- A vacuous implication about all normal results cannot establish totality.
private def missing : Contract Unit Empty := ⟨fun _ => True, fun _ _ => True⟩
example : missing.Refines (fun _ _ => False) := fun _ _ _ h => h.elim
example : ¬ missing.Valid := by
  intro valid
  obtain ⟨x, _⟩ := valid () trivial
  exact nomatch x

-- The actual implementation decides the result, even with a weaker public postcondition.
theorem actual (K : Bool → Prop) (h : anyBool.call () K) : K false := by
  have refines : anyBool.Refines (fun _ y => y = false) := fun _ _ _ _ => trivial
  obtain ⟨_, rfl, post⟩ := anyBool.call_run refines (fun _ _ => ⟨false, rfl⟩) h
  exact post

theorem client (A : Type) (r s : A → Prop) (h : ∃ a, r a)
    (step : ∀ a, r a → s a) : ∃ a, r a ∧ s a :=
  Alaya.Logic.any_witness A r _ h fun a ha => ⟨a, ha, step a ha⟩

run_meta Alaya.Language.audit [
  ``Contract.valid_of_total, ``Contract.call_sound, ``Contract.call_run, ``Contract.call_mono,
  ``Contract.call_andThen, ``Alaya.Logic.cut, ``Alaya.Logic.any_witness, ``actual, ``client]

end SvrTest.Program
