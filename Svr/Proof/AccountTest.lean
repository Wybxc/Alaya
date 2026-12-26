import Svr.Proof.Account

/-! Reach the kernel with proofs for genuinely provable programs.
All three have exactly the same public mathematical statement. -/
namespace Svr.Proofs.AccountTest
open Alaya Alaya.Proof Lean

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def site : Site := ⟨7, 5⟩
private def d : Law := {
  id := "account_test::from_two", args := [("p", .prop), ("q", .prop)]
  requires := [("hp", .var 1), ("hq", .var 0)], ensures := .var 0 }

private def endProof : Code := .ret ⟨8,5⟩ none ⟨"assumption", some ["hq"]⟩
private def program (expression : Raw) (s := site) (hint : Hint := {}) : Program :=
  ⟨site, d, .letE ⟨6,5⟩ expression (.establish s "chosen" (.var 0) hint endProof)⟩

private def author := program (.var 1)
private def input : Input := {basis := Standard.profile}

private def assumption (o : Obligation) : Answer :=
  let idx := o.claim.context.hypotheses.findIdx (· == o.claim.target)
  ⟨o.path, {steps := #[⟨0, .hyp idx⟩], conclusion := 0}⟩

private def compare (candidate : Program) (out : Name) (matchesAuthor : Bool) : MetaM Unit := do
  let .ok t := plan input candidate | throwError "failed to plan positive control"
  unless t.claim.target == d.statement do throwError "wrong theorem"
  let r := Intent.registry input candidate
  let .ok ordered := Intent.align r candidate t.jobs | throwError "wrong positive schedule"
  let _ ← t.check Standard.profile.env (t.jobs.toList.map assumption) out
  -- Check the candidate against itself. Leave its declaration name free
  -- for the independent comparison, to exclude duplicate-name errors.
  let .ok _ ← accountability Standard.profile.env.baseName r candidate t.claim ordered out
    | throwError "a legitimate proof program failed"
  let original := Intent.registry input author
  let result ← accountability Standard.profile.env.baseName original author t.claim ordered out
  if matchesAuthor then
    let .ok verified := result | throwError "exact proof failed"
    addDecl verified
  else
    let .error e := result | throwError "changed program passed the kernel"
    unless e.endsWith "(mismatched obligation)" do throwError "wrong rejection {e}"
    if let .ok _ := Intent.align original author t.jobs then throwError "diagnostics failed"

run_meta do
  compare ⟨site, d, endProof⟩ `Svr.Proofs.AccountTest.dropped false
  compare (program (.var 0)) `Svr.Proofs.AccountTest.changed false
  compare (program (.var 1) ⟨9,1⟩) `Svr.Proofs.AccountTest.relocated false
  compare (program (.var 1) site ⟨"assumption", none⟩) `Svr.Proofs.AccountTest.strategy false
  compare (program (.var 1) site ⟨"auto", some ["hp"]⟩) `Svr.Proofs.AccountTest.permission false
  compare author `Svr.Proofs.AccountTest.original true

theorem same_type (p q : Prop) (hp : p) (hq : q) : q ∧ q ∧ q :=
  ⟨dropped p q hp hq, changed p q hp hq, original p q hp hq⟩

run_meta Svr.audit [``original.accounted, ``same_type]

end Svr.Proofs.AccountTest
