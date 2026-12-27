import Alaya.Language.Metatheory.Completeness
import Alaya.Language.Surface.Function

/-! Relative completeness of the canonical Rust rendering at a fixed signature. -/
namespace Alaya.Language.Rust.FunctionSource
open Alaya Alaya.Proof Alaya.Evidence Alaya.Evidence.Surface

theorem relative_complete {s : ProofSignature} {allowed : List String} {i : Input}
    {d : Proof.Certificate} (named : representable (s.spec allowed) = true)
    (wf : (s.spec allowed).WellFormed i) (ok : (s.spec allowed).Compiled i d) :
    let c := s.spec allowed
    let text := source c d
    let e := quoteProof d
    let p := c.program sites e
    read text = some (c,e) ∧ parseAs c text = .ok p ∧
    reconcile c text (single c p) = .ok p ∧
    p.law.statement = s.statement ∧ p.law.result = s.result.output.1 ∧
    c.Realizes i d sites p e ∧ ∀ out, verify i c text out =
      .ok (.direct (c.root i sites e) none, c.replay i sites e d out) := by
  have realized := Specification.construct sites wf ok
  have parsed := parse_source named realized.exact_proof
  refine ⟨read_source named d,parsed,roundtrip named realized.exact_proof,
    s.lower_statement,rfl,realized,?_⟩
  intro out
  rw [verify, parsed]
  exact realized.checker out

run_meta Alaya.Language.audit [``relative_complete]
#print axioms relative_complete

end Alaya.Language.Rust.FunctionSource
