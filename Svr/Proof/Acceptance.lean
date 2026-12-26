import Alaya.Proof.Acceptance
import Svr.Proof.Surface.Function

/-! From successful validation to program planning, exact Rust text
and publication. The generic validator analysis lives in Alaya. -/
namespace Svr.Proofs.Acceptance
open Lean Alaya Alaya.Proof

export Alaya.Proof.Acceptance (World Session Runs pure_ok bind_ok effect through next)

namespace Session
export Alaya.Proof.Acceptance.Session (mk mctx mref core cref rec recOn casesOn)
end Session

variable {s : Session} {w w' : World}
variable {c : Specification} {i : Input} {d : Proof.Certificate}
    {name : Lean.Name} {decl : Declaration}

abbrev Checked (c : Specification) (i : Input) (d : Proof.Certificate) :=
  Alaya.Proof.Acceptance.Checked i.basis.env (c.claim i) d

namespace Checked
-- Specialize the indices too, so Lean field notation still recognizes
-- the original receiver type.
abbrev mk {c : Specification} {i : Input} {d : Proof.Certificate} :=
  @Alaya.Proof.Acceptance.Checked.mk i.basis.env (c.claim i) d
abbrev compilation (h : Checked c i d) := Alaya.Proof.Acceptance.Checked.compilation h
abbrev allowed (h : Checked c i d) := Alaya.Proof.Acceptance.Checked.allowed h
abbrev typed (h : Checked c i d) := Alaya.Proof.Acceptance.Checked.typed h

example (h : Checked c i d) : Checked c i d :=
  Checked.mk h.compilation h.allowed h.typed
end Checked

theorem candidate_checked
    (h : Runs s (Alaya.Proof.candidate i.basis.env (c.claim i) d name) w (.ok decl) w') :
    Checked c i d := Alaya.Proof.Acceptance.candidate_checked h

theorem validated_checked
    (h : Runs s (Alaya.Proof.validate i.basis.env (c.claim i) d name) w (.ok decl) w') :
    Checked c i d := Alaya.Proof.Acceptance.validated_checked h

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

theorem installed
    (h : Runs s (Alaya.Proof.validate i.basis.env (c.claim i) d (name ++ `judgment))
      w (.ok decl) w') :
    effect s (install i.basis.env (c.claim i) d c.law.id name) w =
    effect s (publishJudgment i.basis.env (c.claim i) c.law.id name decl) w' := by
  unfold install
  rw [next _ h]

/-- The remaining work after validating d. No second Alaya proof and
no additional permissions. Export and accounting can still fail, e.g.
if the destination namespace is occupied. -/
def publishRoot (i : Input) (c : Specification) (loc : Specification.Locations)
    (d : Proof.Certificate) (name : Name) (decl : Declaration) :
    MetaM (Rule × List Answer) := do
  let o := c.root i loc (Alaya.Evidence.quoteProof d)
  let t := Plan.direct o none
  let r ← publishJudgment i.basis.env (c.claim i) c.law.id name decl
  certifyCoverage i.basis.env.baseName t.goals [name,name] (name ++ `complete)
  return (r,[Answer.mk c.law.id d])

def publish (i : Input) (c : Specification) (loc : Specification.Locations)
    (d : Proof.Certificate) (name : Name) (decl : Declaration) :
    MetaM (Rule × List Answer) := do
  let o := c.root i loc (Alaya.Evidence.quoteProof d)
  let result ← publishRoot i c loc d name decl
  certifySource i (c.program loc (Alaya.Evidence.quoteProof d)) (.direct o none) [(0,o)] name
  return result

theorem after_validation (loc : Specification.Locations)
    (h : Runs s (Alaya.Proof.validate i.basis.env (c.claim i) d (name ++ `judgment))
      w (.ok decl) w') :
    effect s (c.replay i loc (Alaya.Evidence.quoteProof d) d name) w =
      effect s (publish i c loc d name decl) w' := by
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
      effect s action w = effect s (publish i c loc d name decl) w' := by
  have ok := Specification.construct loc (wellFormed linked pureLaw h) (validated_compiled h)
  exact ⟨_, _, _, ok, ok.checker name, after_validation loc h⟩

theorem text_complete
    (linked : i.check c.law = .ok ()) (pureLaw : c.law.decreases = none)
    (named : Rust.representable c = true)
    (h : Runs s (Alaya.Proof.validate i.basis.env (c.claim i) d (name ++ `judgment))
      w (.ok decl) w') :
    ∃ p e action, Rust.parseAs c (Rust.source c d) = .ok p ∧
      c.Realizes i d (Rust.sites c) p e ∧
      Rust.verify i c (Rust.source c d) name =
        .ok (.direct (c.root i (Rust.sites c) e) none, action) ∧
      effect s action w = effect s (publish i c (Rust.sites c) d name decl) w' := by
  have ok := Specification.construct (Rust.sites c) (wellFormed linked pureLaw h) (validated_compiled h)
  have parsed := Rust.parse_source named ok.exact_proof
  exact ⟨_, _, _, parsed, ok, by rw [Rust.verify, parsed]; exact ok.checker name,
    after_validation _ h⟩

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
      effect s action w = effect s (publish i c loc d name decl) w' := by
  have wf := wellFormed linked (Rust.FunctionSource.name_parts named).2.2 h
  have ok := Specification.construct Rust.FunctionSource.sites wf (validated_compiled h)
  have parsed := Rust.FunctionSource.parse_source named ok.exact_proof
  refine ⟨Rust.FunctionSource.read_source named d, parsed,
    Rust.FunctionSource.roundtrip named ok.exact_proof, ok, _, ?_, after_validation _ h⟩
  rw [Rust.FunctionSource.verify, parsed]
  exact ok.checker name

run_meta Svr.audit [``pure_ok, ``bind_ok, ``candidate_checked, ``validated_checked, ``validated_compiled,
  ``wellFormed, ``permittedFacts, ``through, ``next, ``installed, ``after_validation, ``complete, ``text_complete, ``function_complete]
#print axioms validated_compiled
#print axioms complete
#print axioms text_complete
#print axioms function_complete

end Svr.Proofs.Acceptance
