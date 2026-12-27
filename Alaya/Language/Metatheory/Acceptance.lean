import Alaya.Proof.Acceptance
import Alaya.Language.Metatheory.Surface.Function

/-! From successful validation to program planning, exact Rust text
and publication. The generic validator analysis lives in Alaya. -/
namespace Alaya.Language.Acceptance
open Lean Alaya Alaya.Proof

open Alaya.Proof.Acceptance

variable {s : Session} {w w' : World}
variable {c : Specification} {i : Input} {d : Proof.Certificate}
    {name : Lean.Name} {decl : Declaration}

theorem validated_compiled
    (h : Runs s (Alaya.Proof.validate i.basis.env (c.claim i) d name) w (.ok decl) w') :
    c.Compiled i d := Alaya.Proof.Acceptance.validated_compiled h

/-- Direct references in the entire certificate respect the independent
specification, including steps unused by its final conclusion. -/
theorem permittedFacts
    (h : Runs s (Alaya.Proof.validate i.basis.env (c.claim i) d name) w (.ok decl) w')
    {x : Alaya.Proof.Step} (mem : x ∈ d.steps.toList)
    {id : Alaya.Id} {args : List RawTy} (fact : x.rule = .fact id args) :
    id ∈ c.allowed ∧ ∃ rule ∈ i.basis.env.rules, rule.id = id :=
  Alaya.Evidence.validated_facts h mem fact

theorem wellFormed
    (linked : i.check c.law = .ok ()) (pureLaw : c.law.decreases = none)
    (h : Runs s (Alaya.Proof.validate i.basis.env (c.claim i) d name) w (.ok decl) w') :
    c.WellFormed i :=
  let checked := validated_checked h
  ⟨linked, pureLaw, checked.allowed, checked.typed⟩

variable {ready : Lean.Environment}

theorem installed {site : Option Site}
    (h : Runs s (validateAndStage i.basis.env (c.claim i) d (name ++ `judgment))
      w (.ok (decl, ready)) w') :
    effect s (install i.basis.env (c.claim i) d c.law.id name site) w =
    effect s (publishJudgment i.basis.env (c.claim i) c.law.id name ready) w' := by
  unfold install
  rw [next _ h]

/-- The remaining work after validating d. No second Alaya proof and
no additional permissions. Export and accounting can still fail, e.g.
if the destination namespace is occupied. -/
def publishRoot (i : Input) (c : Specification) (loc : Specification.Locations)
    (d : Proof.Certificate) (name : Name) (ready : Lean.Environment) :
    MetaM (Rule × List Answer) := do
  let o := c.root i loc (Alaya.Evidence.quoteProof d)
  let t := Plan.direct o none
  let r ← publishJudgment i.basis.env (c.claim i) c.law.id name ready
  certifyCoverage i.basis.env.baseName t.goals [name,name] (name ++ `complete)
  return (r,[Answer.mk c.law.id d])

def publish (i : Input) (c : Specification) (loc : Specification.Locations)
    (d : Proof.Certificate) (name : Name) (ready : Lean.Environment) :
    MetaM (Rule × List Answer) := do
  let o := c.root i loc (Alaya.Evidence.quoteProof d)
  let result ← publishRoot i c loc d name ready
  certifySource i (c.program loc (Alaya.Evidence.quoteProof d)) (.direct o none) [(0,o)] name
  return result

theorem after_validation (loc : Specification.Locations)
    (h : Runs s (validateAndStage i.basis.env (c.claim i) d (name ++ `judgment))
      w (.ok (decl, ready)) w') :
    effect s (c.replay i loc (Alaya.Evidence.quoteProof d) d name) w =
      effect s (publish i c loc d name ready) w' := by
  unfold Specification.replay publish publishRoot installRoot
  dsimp only
  apply through
  apply through
  exact installed h

/-- Start from an actual successful validator action rather than a
compile witness. The same state transition is the first step of replay.
All program planning and reconciliation is discharged constructively. -/
theorem complete (loc : Specification.Locations)
    (linked : i.check c.law = .ok ()) (pureLaw : c.law.decreases = none)
    (h : Runs s (Alaya.Proof.validate i.basis.env (c.claim i) d (name ++ `judgment))
      w (.ok decl) w') :
    ∃ p e action, c.Realizes i d loc p e ∧
      review i p none name = .ok (.direct (c.root i loc e) none, action) ∧
      ∃ ready, Runs s (validateAndStage i.basis.env (c.claim i) d (name ++ `judgment))
        w (.ok (decl, ready)) w' ∧ effect s action w = effect s (publish i c loc d name ready) w' := by
  have ok := Specification.construct loc (wellFormed linked pureLaw h) (validated_compiled h)
  obtain ⟨ready,stage⟩ := validated_stage.mp h
  exact ⟨_, _, _, ok, ok.checker name, ready, stage, after_validation loc stage⟩

/-- Start from a successful run of the unchanged validator. The function
decoder receives the generated text alone. Its output passes both the
independent specification check and the exact lowering comparison. The
remaining effect includes publication and both accounting checks. -/
theorem function_complete
    (linked : i.check c.law = .ok ())
    (named : Rust.FunctionSource.representable c = true)
    (h : Runs s (Alaya.Proof.validate i.basis.env (c.claim i) d (name ++ `judgment))
      w (.ok decl) w') :
    let loc := Rust.FunctionSource.sites
    let text := Rust.FunctionSource.source c d
    let e := Alaya.Evidence.quoteProof d
    let p := c.program loc e
    Rust.FunctionSource.read text = some (c,e) ∧
    Rust.FunctionSource.parseAs c text = .ok p ∧
    Rust.FunctionSource.reconcile c text (Rust.single c p) = .ok p ∧
    c.Realizes i d loc p e ∧ ∃ action,
      Rust.FunctionSource.verify i c text name =
        .ok (.direct (c.root i loc e) none, action) ∧
      ∃ ready, Runs s (validateAndStage i.basis.env (c.claim i) d (name ++ `judgment))
        w (.ok (decl, ready)) w' ∧ effect s action w = effect s (publish i c loc d name ready) w' := by
  have wf := wellFormed linked (Rust.FunctionSource.name_parts named).2.2 h
  have ok := Specification.construct Rust.FunctionSource.sites wf (validated_compiled h)
  have parsed := Rust.FunctionSource.parse_source named ok.exact_proof
  obtain ⟨ready,stage⟩ := validated_stage.mp h
  refine ⟨Rust.FunctionSource.read_source named d, parsed,
    Rust.FunctionSource.roundtrip named ok.exact_proof, ok, _, ?_, ready, stage, after_validation _ stage⟩
  rw [Rust.FunctionSource.verify, parsed]
  exact ok.checker name

run_meta Alaya.Language.audit [``pure_ok, ``bind_ok, ``validated_checked, ``validated_compiled,
  ``wellFormed, ``permittedFacts, ``through, ``next, ``installed, ``after_validation, ``complete, ``function_complete]
#print axioms validated_compiled
#print axioms complete
#print axioms function_complete

end Alaya.Language.Acceptance
