import Alaya.Evidence.Acceptance
import Alaya.Library.Proof
import AlayaTest.Audit

namespace AlayaTest.Acceptance
open Alaya Alaya.Proof Alaya.Proof.Acceptance Alaya.Evidence

private def goal : Claim :=
  {name := "discharge", allowed := ["True.intro"], target := .const "True"}

private def direct : Proof.Certificate := ⟨#[], #[⟨0, .fact "True.intro"⟩], 0⟩

private def reject (claim : Claim) (phase : String) (name := `AlayaTest.Acceptance.failed) :
    Lean.MetaM Unit := do
  let .error err ← validate Catalog.standard claim direct name
    | throwError "unexpected success on {claim.name}"
  unless err.phase == phase do throwError "expected {phase}, got {repr err}"

-- Even an unused extra fact is checked. A valid identity proof in
-- the second step does not give the first step permission to use a rule.
private def extra : Proof.Certificate :=
  ⟨#[], #[⟨0, .fact "True.intro"⟩, ⟨0, .hyp 0⟩], 1⟩

private def identity : Claim :=
  {goal with allowed := [], context := ⟨[], [.const "True"]⟩}

example (s : Session) (w w' : World) (decl : Lean.Declaration) (name : Lean.Name) :
    ¬ Runs s (validate Catalog.standard identity extra name) w (.ok decl) w' := by
  intro h
  have used := validated_facts h (x := ⟨0, .fact "True.intro"⟩) (by simp [extra]) rfl
  exact List.not_mem_nil used.1

-- Use the declared name twice before installation, then try to reuse
-- that name after installation. Structural compilation still succeeds.
run_meta do
  let name := `AlayaTest.Acceptance.discharge
  let .ok (.thmDecl first) ← validate Catalog.standard goal direct name
    | throwError "expected a theorem"
  let .ok cert := elaborate (quoteProof direct) | throwError "quotation failed"
  let .ok (.thmDecl again) ← validate Catalog.standard goal cert name
    | throwError "replay failed"
  unless first.name == name && again.name == name && first.type == again.type &&
      first.value == again.value do throwError "replay changed the declaration"
  Lean.addDecl (.thmDecl again)
  let .ok _ ← candidate Catalog.standard goal direct name
    | throwError "the candidate should compile even if the name is occupied"
  reject goal "kernel" name
  reject {goal with allowed := ["True.intro", "True.intro"]} "catalog"
  reject {goal with allowed := ["missing"]} "catalog"
  reject {goal with allowed := []} "step"
  reject {goal with target := .var 0} "claim"
  let .error err ← validate Catalog.standard identity extra
    | throwError "accepted unused unauthorized fact"
  unless err.phase == "step" && err.step == some 0 do throwError "unexpected error {repr err}"
  let .ok _ ← validate Catalog.standard identity ⟨#[], #[⟨0, .hyp 0⟩], 0⟩
    | throwError "failed to verify identity alone"

example : Claim.holds Catalog.standard.base goal := discharge

run_meta AlayaTest.audit [
  ``pure_ok, ``bind_ok, ``through, ``next, ``candidate_built, ``Built.candidate, ``Built.checked,
  ``candidate_checked, ``validated_trace, ``validated_iff, ``validated_checked, ``validated_compiled,
  ``validated_permitted, ``validated_typed, ``authorized_lookup, ``loaded_lookup, ``compile_checks,
  ``validated_facts, ``compiled_replay, ``validated_complete, ``validated_replay, ``discharge]
#print axioms validated_iff
#print axioms validated_facts
#print axioms validated_replay
#print axioms discharge

end AlayaTest.Acceptance
