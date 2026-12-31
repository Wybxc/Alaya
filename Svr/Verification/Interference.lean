import Svr.VC.Interference
import Svr.Verification.Generate
import Svr.Verification.Inline

/-! Avoid re-evaluating inspection of a whole execution prefix at
each Rust program point. Each equality includes the actual permission
ledger and all successors. No facts about the protocol are assumed. -/
namespace Svr.Verification
open Lean Elab Tactic
open Svr.Rust Svr.Semantics Svr.Logic Svr.VC
open Svr.VC.Interference

def workerRows (source : Expr) (u : Source) (plan : Plan) : MetaM Unit := do
  let sg := u.body.cfg.signature
  unless sg.parameters.head?.any (fun t => t.sharedRef && t.target.isAtomic) do return
  let body := mkApp (mkConst ``Source.body) source
  let mut facts := #[(mkApp (mkConst ``entry) body, toExpr (entry u.body))]
  let abi := mkApp (mkConst ``CFG.signature) (mkApp (mkConst ``Body.cfg) body)
  facts := facts.push (mkApp (mkConst ``Signature.order) abi,toExpr sg.order)
  for r in plan.rows do
    let children ← r.children.mapM fun k => do
      let some child := plan.rows[k]? | throwError "unknown successor in worker proof"
      return child.site
    let lhs := mkApp2 (mkConst ``Interference.point) source (toExpr r.site)
    let rhs := mkApp3 (mkConst ``Interference.row)
      (toExpr u.body.fields.length) (toExpr r.info.action) (toExpr children)
    facts := facts.push (lhs,rhs)
  for (lhs,rhs) in facts, n in [:facts.size] do
    let name := (source.constName! ++ `interference).num n ++ `eq
    discard <| proveChecked name (← Meta.mkEq lhs rhs) (← Meta.mkEqRefl rhs)

elab "svr_interference" : tactic => withMainContext do
  let goal ← getMainTarget
  unless goal.isAppOf ``Interference.start do
    throwError "expected an interference-aware entry obligation"
  let some name := goal.getAppArgs[0]!.constName? | throwError "expected a checked source"
  let mut defs := #[]
  let env ← getEnv
  let base := name ++ `interference
  while env.contains (base.num defs.size ++ `eq) do
    defs := defs.push (mkCIdent (base.num defs.size ++ `eq))
  if defs.isEmpty then throwError "missing checked interference rows for {name}"
  evalTactic (← `(tactic|
    simp only [$[$defs:ident],*, Interference.start, Interference.advance, Interference.row,
      List.map_cons, List.map_nil, actionVC, requireThen, Svr.VC.first, casesVC] <;>
    simp [rmwSafe, rmwState, Rmw.next, Radium.IntType.wrap, Radium.IntType.interpret,
      ScalarType.word, ScalarType.isAddress, Radium.IntType.modulus, Radium.Width.bytes, Radium.Width.log,
      ScalarType.lo, ScalarType.hi, Radium.IntType.min, Radium.IntType.max,
      exactFields, Arithmetic.op, Scalar.eval, Op.apply, fits, bit, get_patch, get_gather,
      read_list, data_list, List.range'_succ, List.idxOf_cons, values]))
end Svr.Verification
