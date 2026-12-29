import Laws.Math.Profile
import Alaya.Language.Planning.Plan
namespace AlayaTest.Language.PlanTest
open Alaya Alaya.Language Alaya.Proof Lean

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private def site : Site := ⟨1,1⟩
private def intTy := RawTy.con "Int"
private def copyLaw : Law := {
  id := "test.copy", args := [("x",intTy)], result := some intTy,
  ensures := equality intTy (.var 0) (.var 1) }
private def client : Program :=
  let lemmaBody := Code.ret site (some (.var 0)) {}
  let letX := Code.letE site (.var 0)
  let call := Code.invoke site "w" ⟨copyLaw.id, [], [.var 0]⟩ {}
  let extra := Code.establish site "same" (equality intTy (.var 0) (.var 2)) {}
  ⟨site, {copyLaw with id := "test.client"}, .localLaw site copyLaw lemmaBody
    (letX (call (extra (.ret site (some (.var 0)) {}))))⟩

private def oneStep (r : Inference) : Proof.Certificate := {steps := #[⟨0, r⟩], conclusion := 0}
private def answer (o : Obligation) : Answer :=
  let cert := if o.claim.context.hypotheses.isEmpty then oneStep (.refl (.var 0))
    else oneStep (.hyp 0)
  ⟨o.path, cert⟩

private def run (p : Program) (out : Name) : MetaM Unit := do
  let .ok plan := plan {basis := Standard.profile} p
    | throwError "{repr (plan {basis := Standard.profile} p)}"
  let answers := plan.jobs.toList.map answer
  let .error e := plan.matchAnswers answers.tail | throwError "missing leaf accepted"
  unless e.startsWith "coverage: missing" do throwError "wrong failure {e}"
  let _ ← plan.check Standard.profile.env answers.reverse out

run_meta run client `AlayaTest.Language.PlanTest.copyTwice

example (x : Int) : ∃ y, y = x := copyTwice x

private def exprTy := RawTy.con "Expr"
private def structural : Program :=
  let d : Law := {
    id := "test.visit", args := [("b", intTy), ("e", exprTy)], decreases := some 1
    ensures := equality exprTy (.var 0) (.var 0) }
  let finish := Code.ret site none {}
  let recCall := fun i => Code.invoke site "" ⟨d.id, [], [.var 3, .var i]⟩ {}
  let both := recCall 1 (recCall 0 finish)
  ⟨site, d, .eliminate site (.value (.var 0))
    [("Const",1,"",finish), ("Var",1,"",finish), ("Add",2,"",both), ("Mul",2,"",both)]⟩

private def reflexive (o : Obligation) : Except String Answer := do
  let (_, lhs, _) ← equation o.claim.target
  return ⟨o.path, oneStep (.refl lhs)⟩

run_meta do
  let .ok p := plan {basis := Laws.Math.profile} structural
    | throwError "{repr (plan {basis := Laws.Math.profile} structural)}"
  let .ok answers := p.jobs.toList.mapM reflexive | throwError "non-equation"
  let _ ← p.check Laws.Math.profile.env answers `AlayaTest.Language.PlanTest.traverse
  unless p.jobs.size == 4 && p.jobs[2]?.map (·.facts.length) == some 2 do
    throwError "wrong induction contexts"

example (n : Int) (e : Laws.Math.Expressions.Expr) : e = e := traverse n e

end AlayaTest.Language.PlanTest
