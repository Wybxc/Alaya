import Alaya.Evidence.Bounds
import Alaya.Proof.Authorization

/-! Exact reconstruction for a successful independent validation. No
front end, solver, certificate search or extra permissions are involved. -/
namespace Alaya.Evidence
open Alaya.Proof Alaya.Proof.Acceptance

variable {s : Session} {w w' : World} {env : Proof.Environment} {claim : Claim}
  {d : Proof.Certificate} {name : Lean.Name} {decl : Lean.Declaration}

/-- Direct native facts in *all* steps were permitted by the fixed
claim and came from the verifier's catalog. This is a statement about
direct dependencies, not their transitive mathematical consequences. -/
theorem validated_facts
    (h : Runs s (validate env claim d name) w (.ok decl) w')
    {x : Step} (mem : x ∈ d.steps.toList) {id : Alaya.Id} {args : List RawTy}
    (fact : x.rule = .fact id args) :
    id ∈ claim.allowed ∧ ∃ rule ∈ env.rules, rule.id = id := by
  obtain ⟨_, built, _⟩ := validated_trace h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, auth, loaded, _, compiled, _, _⟩ := built
  obtain ⟨rule, proof, lookup⟩ := (compile_checks compiled).2 x mem id args fact
  obtain ⟨permitted, origin⟩ := authorized_lookup auth (loaded_lookup loaded lookup)
  exact ⟨permitted, rule, origin⟩

/-- Project a fixed judgment's structural compilation directly to a
quotation theorem. This identity preserves validation failures too. -/
theorem compiled_replay (h : Compiled env claim d) :
    (quoteProof d).HoleFree ∧ elaborate (quoteProof d) = .ok d ∧
    ∀ dest, (elaborate (quoteProof d)).map (fun c => validate env claim c dest) =
      .ok (validate env claim d dest) := by
  obtain ⟨_, _, _, _, _, ok⟩ := h
  obtain ⟨explicit, exactProof, same⟩ := compiled_complete ok
  exact ⟨explicit, exactProof, same env⟩

theorem validated_complete
    (h : Runs s (validate env claim d name) w (.ok decl) w') :
    (quoteProof d).HoleFree ∧ elaborate (quoteProof d) = .ok d ∧
    (elaborate (quoteProof d)).map (fun c => validate env claim c name) =
      .ok (validate env claim d name) := by
  obtain ⟨explicit, exactProof, same⟩ := compiled_replay (validated_compiled h)
  exact ⟨explicit, exactProof, same name⟩

/-- The action obtained by elaborating the quoted evidence has the
same result at the same initial state. No claim about repeating impure
operations from a *different* state is needed. -/
theorem validated_replay
    (h : Runs s (validate env claim d name) w (.ok decl) w') :
    ∃ action, (elaborate (quoteProof d)).map (fun c => validate env claim c name) =
        .ok action ∧ Runs s action w (.ok decl) w' :=
  ⟨_, (validated_complete h).2.2, h⟩

end Alaya.Evidence
