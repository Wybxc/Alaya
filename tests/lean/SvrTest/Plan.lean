import Svr.Verification.Generate

namespace SvrTest.Plan
open Svr.Semantics Svr.Rust Svr.VC Svr.Verification Lean

/-- Exponentially many paths but exactly 3*n + 1 distinct sites. -/
private def diamonds (n : Nat) : Source :=
  let blocks := (List.range n).flatMap fun i =>
    let k := 3*i
    [BasicBlock.mk [] (.switch (.read ⟨none,0⟩) [(0,k+1)] (k+2)),
     ⟨[],.jump (k+3)⟩, ⟨[],.jump (k+3)⟩]
  ⟨⟨⟨⟨[⟨0,1⟩], [], [], false⟩, [], blocks ++ [⟨[],.ret⟩]⟩, []⟩, [], []⟩

private def reject (name : Name) (s : Source) (p : Plan) : MetaM Unit := do
  let env ← getEnv
  let accepted ← try
    let _ ← generate name (toExpr s) (← Meta.mkListLit (mkConst ``Svr.Spec.PublicSpec) []) p
    pure true
  catch _ => pure false
  finally setEnv env
  if accepted then throwError "accepted invalid plan {name}"

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
run_meta do
  let s := diamonds 16
  let loop := {s with body.cfg.blocks := [⟨[], .jump 0⟩]}
  let .error why := Plan.build loop | throwError "accepted a back edge with no invariant"
  unless why.startsWith "cyclic MIR" do throwError "unexpected rejection {why}"
  for invalid in [Range.mk 0 (2^128), Range.mk (-(2^127)-1) 0, Range.mk 1 0] do
    let bad := {s with body.cfg.locals := [invalid]}
    let .error "invalid or unrepresentable scalar range" := Plan.build bad
      | throwError "invalid local layout passed validation"
  let .ok p := Plan.build s | throwError "diamond generation failed"
  unless p.rows.size == 49 do throwError "expected 49 shared rows, got {p.rows.size}"
  let body ← defineChecked `SvrTest.Plan.source (toExpr s)
  let lib ← Meta.mkListLit (mkConst ``Svr.Spec.PublicSpec) []
  let result ← generate `SvrTest.Plan.shared body lib p
  unless result.root.rank == 33 do throwError "incorrect topological rank"
  Alaya.Language.audit [result.root.proof.constName!]
  let some root := p.rows.back? | throwError "missing root"
  let replace := fun r => Plan.mk (p.rows.pop.push r)
  reject `SvrTest.Plan.omit s (replace {root with children := root.children.drop 1})
  reject `SvrTest.Plan.redirect s (replace {root with children := root.children.reverse})
  reject `SvrTest.Plan.rank s (replace {root with rank := 0})
  reject `SvrTest.Plan.suffix s (Plan.mk p.rows.pop)
  let wrong := {root.info with action := .jump ⟨⟨⟨1,0⟩,[],Storage.entry s.body.cfg⟩,[]⟩}
  reject `SvrTest.Plan.omitted s (replace {root with info := wrong, children := root.children.take 1})

end SvrTest.Plan
