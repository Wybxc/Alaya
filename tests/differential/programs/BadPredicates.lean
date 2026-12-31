import Svr.Verification.Check
import Alaya.BI.Basis

/-! Keep the mathematical library and all other inputs fixed. Recompute the
proof from the modified MIR or annotation without consulting a cached plan. -/
set_option maxHeartbeats 420000000
set_option maxRecDepth 24000

namespace RejectedPredicates
open Lean Svr.Verification Svr.Protocol Svr.Spec Svr.Rust

private def expect (imports : Imports) (label why : String) (f : Input.Procedure) :
    Lean.Elab.Term.TermElabM Unit := do
  let saved ← Lean.Elab.Term.saveState
  let message ← try
    discard <| Assertions.certify Alaya.BI.profile imports `RejectedPredicates.Attempt f
    pure ""
  catch ex => ex.toMessageData.toString
  saved.restore
  if message.isEmpty then throwError "accepted {label}"
  unless message.contains why do throwError "wrong rejection for {label}: {message.take 360}"

private def breakWrite (stmt : Statement) : Statement :=
  match stmt with
  | .storeIndex holder index _ => .storeIndex holder index (.num 0)
  | _ => stmt

run_cmd Lean.Elab.Command.liftTermElabM do
  let data ← Lean.ofExcept (Input.decode (include_str
    "../../../examples/target/alaya/contracts/reverse/example.json"))
  let imports ← checkImports Alaya.BI.profile `RejectedPredicates.Book data.libraries
  let some item := data.functions.find? (·.label == "reverse::reverse")
    | throwError "missing Rust function"
  let f := item.toProcedure
  let [entry,head] := f.proofs | throwError "missing assertions"
  let some ⟨.contract ghosts pre post,entryRules⟩ := entry.predicate | throwError "missing contract"
  let some ⟨.invariant locals inv measure,stepRules⟩ := head.predicate | throwError "missing invariant"
  let some rank := measure | throwError "missing rank"
  let changeHead := fun claim rules =>
    { f with proofs := [entry,{head with predicate := some ⟨claim,rules⟩}] }
  let changeEntry := fun claim rules =>
    { f with proofs := [{entry with predicate := some ⟨claim,rules⟩},head] }
  let blocks := f.cfg.blocks.map fun b => {b with statements := b.statements.map breakWrite}
  expect imports "store a constant" "preservation or exit failed"
    {f with cfg := {f.cfg with blocks}}
  expect imports "nondecreasing rank" "preservation or exit failed"
    (changeHead (.invariant locals inv (some {rank with args := [.ghost "done"]})) stepRules)
  expect imports "loop variable in the wrong slot" "from the spatial precondition"
    (changeHead (.invariant locals {inv with args := inv.args.set 3 (.value (.num 0))} measure) stepRules)
  expect imports "false postcondition" "preservation or exit failed"
    (changeEntry (.contract ghosts pre {post with fn := pre.fn}) entryRules)
  expect imports "missing mathematical argument" "unbound ghost"
    (changeHead (.invariant locals inv (some {rank with args := [.ghost "absent"]})) stepRules)
  expect imports "duplicated rule" "duplicate rule"
    (changeHead (.invariant locals inv measure) (stepRules ++ stepRules))
  expect imports "wrong explicit application" "cannot instantiate"
    (changeEntry (.contract ghosts pre post) (entryRules ++ stepRules))
  expect imports "missing proof for exit" "preservation or exit failed"
    (changeHead (.invariant locals inv measure) (stepRules.take 1))
  expect imports "same premise on both edges" "from the spatial precondition"
    (changeHead (.invariant locals {inv with args := inv.args.set 2 (inv.args[3]?.getD .result)} measure)
      stepRules)
  expect imports "unbound variable in contract" "unbound ghost"
    (changeEntry (.contract ghosts pre {post with args := post.args.set 3 (.ghost "todo")}) entryRules)
  expect imports "detached marker" "missing proof script" {f with proofs := [entry]}
  expect imports "no evidence of entry" "from the spatial precondition"
    (changeEntry (.contract ghosts pre post) [])

private def alterOwner (f : Input.Procedure) (edit : Statement → Statement) : Input.Procedure :=
  {f with cfg := {f.cfg with blocks := f.cfg.blocks.map fun b =>
    {b with statements := b.statements.map edit}}}

run_cmd Lean.Elab.Command.liftTermElabM do
  let data ← Lean.ofExcept (Input.decode (include_str
    "../../../examples/target/alaya/contracts/owned/example.json"))
  let imports ← checkImports Alaya.BI.profile `RejectedPredicates.Links data.libraries
  let some item := data.functions.find? (·.label == "owned::reverse")
    | throwError "missing owned reverse"
  let f := item.toProcedure
  let [entry,head] := f.proofs | throwError "missing ownership assertions"
  let some ⟨.invariant locals inv (some rank),rules⟩ := head.predicate | throwError "missing rank"
  let wrong := PredicateClaim.invariant locals inv (some {rank with args := [.ghost "done"]})
  expect imports "unbounded owned iteration" "preservation or exit failed"
    {f with proofs := [entry,{head with predicate := some ⟨wrong,rules⟩}]}
  expect imports "duplicate the next link" "an owned field must be taken"
    (alterOwner f fun
      | .storeMember _ _ _ (.num 0) => .nop
      | s => s)
  expect imports "copy the previous node" "expected a moved owner"
    (alterOwner f fun
      | .storeMember p off ty (.read (.move src)) => .storeMember p off ty (.read (.copy src))
      | s => s)
  expect imports "lose the previous node" "preservation or exit failed"
    (alterOwner f fun
      | .storeMember p off ty (.read (.move _)) => .storeMember p off ty (.num 0)
      | s => s)
  let some (_,i) := f.cfg.blocks.zipIdx.find? (fun (b,_) => b.statements.any fun
    | .storeMember _ _ _ (.num 0) => true
    | _ => false)
    | throwError "missing take"
  expect imports "enter in the middle of a field transfer" "requires a preceding take or drop"
    {f with cfg := {f.cfg with blocks := f.cfg.blocks ++ [⟨[],.jump i⟩]}}

end RejectedPredicates
