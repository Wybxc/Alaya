import Svr.VC.Point
import Alaya.Language.Basis

/-! Focus an inline script *after* reducing its prefix, under its branch
hypotheses. A hole remains an error even for a trivially true continuation. -/
namespace Svr.Verification
open Svr.Semantics Svr.Logic
open Svr.Rust Svr.VC Lean Elab Tactic

@[simp] theorem observe_data (r : Values) : ofFields r.data = r := rfl

@[simp] theorem read_tail (r : Values) (i : Nat) :
    ofFields r.data.tail i = r (i+1) := by simp [ofFields,Values.get]

theorem read_drop (r : Values) (n i : Nat) :
    ofFields (r.data.drop n) i = r (n+i) := by simp [ofFields,Values.get]

theorem read_take (r : Values) (n i : Nat) :
    ofFields (r.data.take n) i = if i < n then r i else 0 := by
  by_cases h : i < n
  · simp [ofFields,Values.get,h]
  · have none : (r.data.take n)[i]? = none := List.getElem?_eq_none (by simp; omega)
    simp [ofFields,Values.get,none,h]

theorem read_list (v : Int) (vs : List Int) (i : Nat) :
    ofFields (v :: vs) i = (v :: vs)[i]?.getD 0 := rfl

theorem data_list (vs : List Int) : (ofFields vs).data = vs := rfl

private theorem supply {p : Point} {m : Method} {s : Values} {goal : Prop} (h : goal) :
    Svr.VC.Goal p m s goal := by unfold Svr.VC.Goal; exact h

private theorem byLe {s : Values} {a b : Scalar} (h : Int.le (a.eval s) (b.eval s)) :
    Assertion s (.bin .le a b) := by
  simp only [Assertion, Scalar.eval, Op.apply, bit, ite_eq_left (show a.eval s ≤ b.eval s from h)]

private theorem byLt {s : Values} {a b : Scalar} (h : Int.lt (a.eval s) (b.eval s)) :
    Assertion s (.bin .lt a b) := by
  simp only [Assertion, Scalar.eval, Op.apply, bit, ite_eq_left (show a.eval s < b.eval s from h)]

private theorem byEq {s : Values} {a b : Scalar} (h : a.eval s = b.eval s) :
    Assertion s (.bin .eq a b) := by
  simp [Assertion, Scalar.eval, Op.apply, bit, h]

private def location (p : Lean.Expr) : MetaM MessageData := do
  if p.isAppOfArity ``Point.mk 2 then
    let args := p.getAppArgs
    return m!"bb{args[0]!}[{args[1]!}]"
  return m!"{p}"

private abbrev Rules := Array (String × Name)

-- User strings only select a rule from the host's Alaya environment.
-- In particular neither a Lean tactic nor a Lean declaration name is parsed.
def rulesFor (basis : Alaya.Language.Basis) (scripts : List Svr.Spec.ProofSite) :
    MetaM (Array StrLit × Array Ident) := do
  let mut ids := #[]
  let mut names := #[]
  for s in scripts do
    for (_, step) in s.steps do
      if let .rule id _ _ := step then
        if ids.contains id then continue
        let .ok table := basis.env.authorize [id]
          | throwError "proof! at {s.point}: unknown or excluded Alaya rule {id}"
        let some r := table.get? id | throwError "proof! at {s.point}: unauthorized rule {id}"
        unless r.params == 0 do throwError "proof! at {s.point}: expected a monomorphic inline rule"
        ids := ids.push id
        names := names.push (mkIdent r.theoremName)
  return (ids.map Syntax.mkStrLit, names)

private def valueAt (s x : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``Scalar.eval) s x

private def relation (s x : Lean.Expr) : MetaM Lean.Expr := do
  unless x.isAppOfArity ``Scalar.bin 3 do throwError "expected an integer comparison"
  let args := x.getAppArgs
  let a := valueAt s args[1]!
  let b := valueAt s args[2]!
  let op := args[0]!
  if op.isConstOf ``Op.eq then return ← Meta.mkEq a b
  if op.isConstOf ``Op.le then return mkApp2 (mkConst ``Int.le) a b
  if op.isConstOf ``Op.lt then return mkApp2 (mkConst ``Int.lt) a b
  throwError "expected an integer equality or order premise"

private def applyRule (rules : Rules) (how s : Lean.Expr) : TacticM Unit := do
  let app := how.getAppArgs
  let .lit (.strVal id) := app[0]! | throwError "expected Alaya rule ID"
  let some (_, name) := rules.find? (·.1 == id) | throwError "unknown rule {id}"
  let some args ← Meta.getListLit? app[1]! | throwError "expected terms"
  let some premises ← Meta.getListLit? app[2]! | throwError "expected premises"
  let term := mkAppN (mkConst name) (args.map (valueAt s))
  Meta.check term
  let goals ← (← getMainGoal).apply term
  unless goals.length == premises.size do throwError "wrong number of rule premises for {id}"
  for g in goals, premise in premises do
    setGoals [g]
    if premise.isAppOf ``Option.some then
      let claim ← relation s premise.appArg!
      unless ← Meta.isDefEq claim (← g.getType) do
        throwError "local proof has the wrong statement for {id}"
      evalTactic (← `(tactic| first | assumption | simp [Scalar.eval, Op.apply, bit, values, get_patch, get_gather, read_list, read_drop, read_take, List.idxOf_cons, List.range'_succ]))
    else
      evalTactic (← `(tactic| (try simp [Scalar.eval, Op.apply, bit, values, get_patch, get_gather, read_list, read_drop, read_take, List.idxOf_cons, List.range'_succ]); all_goals omega))
    unless (← getGoals).isEmpty do throwError "unproved premise of {id}"

private partial def discharge (rules : Rules) : TacticM Unit := withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  if !goal.isAppOfArity ``Svr.VC.Goal 4 then
    let g ← getMainGoal
    try
      evalTactic (← `(tactic| first | trivial | omega))
    catch e =>
      throwError "unproved verification condition\n{MessageData.ofGoal g}\n{e.toMessageData}"
    return
  let args := goal.getAppArgs
  let pos ← location args[0]!
  let how := args[1]!
  evalTactic (← `(tactic| apply supply))
  let localClaim := args[3]!.isAppOfArity ``Assertion 2
  if localClaim && !how.isAppOf ``Method.rule then
    evalTactic (← `(tactic| simp [Assertion, Scalar.eval, Op.apply, bit, values, get_patch, get_gather, read_list, read_drop, read_take, List.idxOf_cons, List.range'_succ]))
    if (← getGoals).isEmpty then
      if how.isConstOf ``Method.hole then throwError "proof! at {pos} has an open VC\n⊢ True"
      return
  if how.isConstOf ``Method.hole then
    throwError "proof! at {pos} has an open VC\n{MessageData.ofGoal (← getMainGoal)}"
  try
    if how.isAppOf ``Method.rule then
      if localClaim then evalTactic (← `(tactic| first | apply byLe | apply byLt | apply byEq))
      applyRule rules how args[2]!
    else if how.isAppOf ``Method.exact then
      -- For a local assertion the translator has already compared the
      -- complete scalar expressions. An ambient goal needs its own check.
      unless localClaim do
        let fact := how.appArg!
        let target ← getMainTarget
        let scalar ← Meta.mkEq (valueAt args[2]! fact) (toExpr (1 : Int))
        unless ← Meta.isDefEq scalar target do
          let claim ← relation args[2]! fact
          unless ← Meta.isDefEq claim target do throwError "local fact does not match the goal"
      evalTactic (← `(tactic| first | assumption | trivial))
    else
      evalTactic (← `(tactic| repeat' first | apply And.intro | intro))
      let goals ← getGoals
      for g in goals do
        setGoals [g]
        discharge rules
        unless (← getGoals).isEmpty do throwError "open inline goal"
  catch e =>
    throwError "proof! at {pos} could not discharge its VC\n{e.toMessageData}"

elab "svr_discharge" "[" ids:str,* "]" "[" names:ident,* "]" : tactic =>
  discharge ((ids.getElems.map TSyntax.getString).zip (names.getElems.map TSyntax.getId))

def checkHoles (scripts : List Svr.Spec.ProofSite) : MetaM Unit := do
  for script in scripts do
    if script.steps.any (fun step => match step.2 with | .hole => true | _ => false) then
      throwError "proof! at {script.point} has an open VC"

end Svr.Verification
