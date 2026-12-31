import Svr.Verification.Generate
import SvrTest.ControlFlow

namespace SvrTest.Plan
open Svr.Semantics Svr.Rust Svr.VC Svr.Verification Lean

/-- Exponentially many paths but exactly 3*n + 1 distinct sites. -/
private def diamonds (n : Nat) : Source :=
  let blocks := (List.range n).flatMap fun i =>
    let k := 3*i
    [BasicBlock.mk [] (.switch (.read (.copy (.direct 1))) [(0,k+1)] (k+2)),
     ⟨[],.jump (k+3)⟩, ⟨[],.jump (k+3)⟩]
  ⟨⟨⟨⟨[.bool ⟨1,1⟩], .product ⟨0,1⟩ none [],false⟩, [], blocks ++ [⟨[],.ret⟩]⟩, []⟩, [], []⟩

private def reject (name : Name) (s : Source) (p : Plan) : MetaM Unit := do
  let env ← getEnv
  let accepted ← try
    let _ ← generate [] name (toExpr s) (← Meta.mkListLit (mkConst ``Svr.Spec.PublicSpec) []) s.body p
    pure true
  catch _ => pure false
  finally setEnv env
  if accepted then throwError "accepted invalid plan {name}"

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
run_meta do
  let s := diamonds 16
  let loop := {s with body.cfg.blocks := [⟨[], .jump 0⟩]}
  let .ok spin := Plan.build loop .partial | throwError "missing partial loop"
  let some index := spin.rows.findIdx? (·.loop.isSome) | throwError "missing guarded cut"
  let some head := spin.rows[index]? | throwError "missing loop row"
  unless head.loop.any (·.rank.isNone) do throwError "invented a termination rank"
  let lib ← Meta.mkListLit (mkConst ``Svr.Spec.PublicSpec) []
  let proof ← generate [] `SvrTest.Plan.spin (toExpr loop) lib loop.body spin .partial
  Alaya.Language.audit [proof.root.proof.constName!]
  reject `SvrTest.Plan.noGuard loop ⟨spin.rows.set! index {head with loop := none}⟩
  for invalid in [RustType.enumeration ⟨16,16⟩ "tag" (2^128+1) false,
      .enumeration ⟨16,16⟩ "signed" (2^127+1) true, .enumeration ⟨1,1⟩ "empty" 0 false,
      .int ⟨1,1⟩ .u64, .bool ⟨8,8⟩, .int ⟨4,3⟩ .u32,
      .product ⟨2,1⟩ none [(0,.bool ⟨1,1⟩),(0,.bool ⟨1,1⟩)]] do
    let bad := {s with body.cfg.locals := [invalid]}
    let .error "invalid or unrepresentable Rust layout" := Plan.build bad
      | throwError "invalid local layout passed validation"
  let .ok p := Plan.build s | throwError "diamond generation failed"
  unless p.rows.size == 49 do throwError "expected 49 shared rows, got {p.rows.size}"
  let body ← defineChecked `SvrTest.Plan.source (toExpr s)
  let lib ← Meta.mkListLit (mkConst ``Svr.Spec.PublicSpec) []
  let result ← generate [] `SvrTest.Plan.shared body lib s.body p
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

-- A genuine loop must close its abstract back edge at the verified
-- header. Dropping that row's induction or redirecting the back edge
-- must fail even if all acyclic rows are unchanged.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
run_meta do
  let u : Source := ⟨SvrTest.ControlFlow.countdown,[],[]⟩
  let .ok p := Plan.build u | throwError "failed to plan countdown"
  let some i := p.rows.findIdx? (·.loop.isSome) | throwError "missing loop annotation"
  let some head := p.rows[i]? | throwError "missing loop header"
  let some j := p.rows.findIdx? (·.children.contains i) | throwError "missing back edge"
  let some back := p.rows[j]? | throwError "missing loop body"
  let source ← defineChecked `SvrTest.Plan.cyclicSource (toExpr u)
  let lib ← Meta.mkListLit (mkConst `Svr.Spec.PublicSpec) []
  let result ← generate [] `SvrTest.Plan.loop source lib u.body p
  Alaya.Language.audit [result.root.proof.constName!]
  reject `SvrTest.Plan.openLoop u ⟨p.rows.set! i {head with loop := none}⟩
  reject `SvrTest.Plan.redirectLoop u ⟨p.rows.set! j {back with children := [0]}⟩
  reject `SvrTest.Plan.forgedLoop u ⟨p.rows.set! j {back with site := head.site}⟩

end SvrTest.Plan
