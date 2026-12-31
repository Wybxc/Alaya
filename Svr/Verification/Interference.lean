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
  let base := source.constName! ++ `interference
  let mut sites := #[]
  let mut loops := #[]
  -- Stop the entry proof at its first stable loop header. A cycle's
  -- preservation proof checks its own steps from that point onward.
  let mut heights : Array Nat := #[]
  let mut extra := 0
  for r in plan.rows, n in [:plan.rows.size] do
    let site ← defineChecked (base.num n ++ `site) (toExpr r.site)
    sites := sites.push site
    extra := r.children.foldl (fun m k => max m (heights[k]?.getD 0)) 0
    heights := heights.push (if r.loop.isSome then 0 else extra+1)
    if r.loop.isSome then
      loops := loops.push (← Meta.mkAppM ``Prod.mk #[site,toExpr extra])
  let headers ← Meta.mkListLit (← Meta.mkAppM ``Prod #[mkConst ``Site,mkConst ``Nat]) loops.toList
  let fragments := mkApp2 (mkConst ``Fragments.mk) (toExpr extra) headers
  discard <| defineChecked (source.constName! ++ `fragments) fragments
  let some first := sites.back? | throwError "missing worker entry"
  let body := mkApp (mkConst ``Source.body) source
  let mut facts := #[(mkApp (mkConst ``entry) body, first)]
  let abi := mkApp (mkConst ``CFG.signature) (mkApp (mkConst ``Body.cfg) body)
  facts := facts.push (mkApp (mkConst ``Signature.order) abi,toExpr sg.order)
  for r in plan.rows, site in sites do
    let children ← r.children.mapM fun k => do
      let some child := sites[k]? | throwError "unknown successor in worker proof"
      return child
    let lhs := mkApp2 (mkConst ``Interference.point) source site
    let rhs := mkApp3 (mkConst ``Interference.row)
      (toExpr u.body.fields.length) (toExpr r.info.action) (← Meta.mkListLit (mkConst ``Site) children)
    facts := facts.push (lhs,rhs)
  for (lhs,rhs) in facts, n in [:facts.size] do
    let name := base.num n ++ `eq
    discard <| proveChecked name (← Meta.mkEq lhs rhs) (← Meta.mkEqRefl rhs)

elab "svr_interference" : tactic => withMainContext do
  let target ← getMainTarget
  let goal := if target.isAppOf ``Not then target.appArg! else target
  unless goal.isAppOf ``Interference.start || goal.isAppOf ``Interference.preserve do
    throwError "expected an interference-aware entry or loop obligation"
  let some name := goal.getAppArgs[0]!.constName? | throwError "expected a checked source"
  let mut defs := #[]
  let env ← getEnv
  let base := name ++ `interference
  while env.contains (base.num defs.size ++ `eq) do
    defs := defs.push (mkCIdent (base.num defs.size ++ `eq))
  if defs.isEmpty then throwError "missing checked interference rows for {name}"
  defs := defs.push (mkCIdent (name ++ `fragments))
  let mut sites := #[]
  while env.contains (base.num sites.size ++ `site) do
    sites := sites.push (mkCIdent (base.num sites.size ++ `site))
  evalTactic (← `(tactic|
    simp only [$[$defs:ident],*, Interference.start, Interference.preserve,
      List.forall_mem_cons, List.forall_mem_nil, Interference.advance, Interference.stop, Interference.row,
      List.map_cons, List.map_nil, actionVC, requireThen, Svr.VC.first, casesVC] <;>
    simp [$[$sites:ident],*, ↓Interference.boundary, ↓Spatial.Shared.get_refresh_zero,
      ↓Spatial.Shared.get_refresh_succ, ↓Spatial.Shared.refresh_twice, rmwSafe, rmwState, Rmw.next, Radium.IntType.wrap, Radium.IntType.interpret,
      ScalarType.word, ScalarType.isAddress, Radium.IntType.modulus, Radium.Width.bytes, Radium.Width.log,
      ScalarType.lo, ScalarType.hi, Radium.IntType.min, Radium.IntType.max,
      exactFields, Arithmetic.op, Scalar.eval, Op.apply, fits, bit, ↓get_patch, ↓get_gather, ↓reduceIte,
      read_list, data_list, List.range'_succ, List.idxOf_cons, values]))
end Svr.Verification
