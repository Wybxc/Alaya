import Alaya.Proof.History
import Alaya.Proof.Conversion
import Alaya.Library.Proof
import AlayaTest.Audit

namespace AlayaTest.History
open Alaya Alaya.Proof Alaya.Proof.Acceptance

private def truth : Raw := .const "True"
private def applied : Raw := .app (.lam .prop (.var 0)) truth
private def goal : Claim :=
  {name := "wrap", params := 1, context := ⟨[.param 0], [truth]⟩, target := applied}

-- The conclusion need not be last. Converting an assumption does not
-- require any permission to use a global theorem about True.
private def wrap : Certificate :=
  ⟨#[], #[⟨0, .hyp 0⟩, ⟨0, .convert applied 0 1⟩, ⟨0, .refl truth⟩], 1⟩

private def escape : Certificate :=
  ⟨#[⟨0, .assumption truth⟩], #[⟨1, .hyp 0⟩, ⟨0, .convert applied 0 1⟩], 1⟩

variable {s : Session} {w w' : World} {decl : Lean.Declaration} {name : Lean.Name}

theorem converted (ok : Runs s (validate Catalog.standard goal wrap name) w (.ok decl) w') :
    ∃ (reg : ValidRegistry Catalog.standard.model) (c : AtStep reg.sig),
      c.frame.ctx = goal.context ∧ c.tr.params.size = goal.params ∧
      c.Equivalent applied truth := by
  obtain ⟨reg, tr, _, _, _, _, size, _, ⟨hist⟩⟩ := validated_history ok
  obtain ⟨c, site⟩ := hist.retrieve (i := 1) (x := ⟨0, .convert applied 0 1⟩)
    rfl hist.conclusion
  have accepted : c.infer (.convert applied 0 1) =
      .ok (hist.final.statement, hist.final.proof) := site.inferred
  obtain ⟨h, read, stmt, _, eq⟩ := c.convert_sound reg.types.unique reg.unique accepted
  obtain ⟨_, _, _, prior⟩ := hist.reference site (j := 0) (y := ⟨0, .hyp 0⟩) rfl read
  have source : some truth = some h.statement := hist.root_hypothesis prior
  rw [stmt, ← Option.some.inj source] at eq
  exact ⟨reg, c, hist.root_context site rfl, by rw [site.translation, size], eq⟩

-- The root has its own copy of the very same proposition. It cannot
-- excuse referencing the proof of that proposition in a child scope.
theorem no_escape : ¬ Runs s (validate Catalog.standard goal escape name) w (.ok decl) w' := by
  intro ok
  obtain ⟨_, _, _, _, _, _, _, _, ⟨hist⟩⟩ := validated_history ok
  obtain ⟨c, site⟩ := hist.retrieve (i := 1) (x := ⟨0, .convert applied 0 1⟩)
    rfl hist.conclusion
  have accepted : c.infer (.convert applied 0 1) =
      .ok (hist.final.statement, hist.final.proof) := site.inferred
  obtain ⟨_, _, read, _⟩ := c.convert_iff.mp accepted
  have clash : 1 = 0 :=
    (hist.reference site (j := 0) (y := ⟨1, .hyp 0⟩) rfl read).2.1
  contradiction

run_meta do
  let .ok decl ← validate Catalog.standard goal wrap `AlayaTest.History.installed
    | throwError "failed to convert a root hypothesis"
  Lean.addDecl decl
  let .error err ← validate Catalog.standard goal escape
    | throwError "converted across a binder"
  unless err.phase == "step" && err.step == some 1 && err.scope == some 0 do
    throwError "wrong error {repr err}"

example : Claim.holds Catalog.standard.base goal := installed

run_meta AlayaTest.audit [
  ``Frame.push_context, ``Frame.root_context, ``compile_history, ``AtStep.hypothesis,
  ``History.visit, ``History.retrieve, ``History.reference, ``History.root_context,
  ``History.root_variables, ``History.root_hypothesis, ``History.parents, ``History.child,
  ``translation_size, ``Compiled.history, ``validated_history, ``converted, ``no_escape, ``installed]
#print axioms validated_history
#print axioms converted
#print axioms no_escape

end AlayaTest.History
