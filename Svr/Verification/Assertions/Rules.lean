import Svr.Verification.Assertions.Flow
import Svr.Verification.Inline

/-! Explicit evidence and automatic arithmetic have different roles. An
exported rule must first have the expected spatial domain, in the given
parameter order. Only its mathematical premises are left to the solver. -/
namespace Svr.Verification.Assertions
open Lean Svr.Rust Svr.Semantics

structure Answer where
  proof : Expr
  used : List Svr.Spec.Member := []
  deriving Inhabited

def abstractOver (name : Name) (ty : Expr) (k : Expr → MetaM Answer) : MetaM Answer :=
  Meta.withLocalDeclD name ty fun x => do
    let ans ← k x
    return {ans with proof := ← Meta.mkLambdaFVars #[x] ans.proof}

private theorem emod_eq (x y : Int) : Int.emod x y = x % y := rfl
private theorem sub_eq (x y : Int) : Int.sub x y = x - y := rfl
private theorem add_eq (x y : Int) : Int.add x y = x + y := rfl
private theorem mul_eq (x y : Int) : Int.mul x y = x * y := rfl
private theorem le_iff (x y : Int) : Int.le x y ↔ x ≤ y := Iff.rfl
private theorem lt_iff (x y : Int) : Int.lt x y ↔ x < y := Iff.rfl

/-- An unsuccessful attempt has no effect on the environment, interleaved
branches or the diagnostic log. The returned expression is always checked. -/
def arithmetic (p : Expr) : MetaM (Option Expr) := do
  if p.isConstOf ``True then return some (mkConst ``True.intro)
  let state ← saveState
  try
    let goal ← Meta.mkFreshExprSyntheticOpaqueMVar p
    let tac ← `(tactic|
      (try simp [Svr.Spec.allowedResult, Op.apply, bit, Radium.Handle.radix, le_iff, lt_iff, emod_eq, sub_eq, add_eq, mul_eq, Alaya.Arithmetic.twicePlusOne,
        Rmw.next, Radium.IntType.wrap, Radium.IntType.interpret,
        ScalarType.word, ScalarType.isAddress, Radium.IntType.modulus, Radium.Width.bytes, Radium.Width.log,
        Alaya.Arithmetic.twicePlusTwo, Scalar.eval, Svr.Spec.PublicSpec.clauses,
        Svr.Spec.PublicSpec.withViews, Svr.Spec.Formula.holds, Svr.Logic.get_snapshot,
        Svr.Verification.read_list, Svr.Verification.data_list] at *) <;>
      (try simp [Values.get, ofFields] at *) <;> omega)
    let (rest,_) ← Elab.runTactic goal.mvarId! tac
    let e ← instantiateMVars goal
    if rest.isEmpty && !e.hasMVar && !e.hasSorry && !(← Core.getMessageLog).hasErrors then
      return some e
  catch _ => pure ()
  state.restore
  return none

open Alaya.BI (expose)

/-- A pure equality can change arguments of any assertion. Use ordinary
congruence. Neither the predicate nor the represented resource is updated. -/
partial def sameArguments (p q : Expr) : MetaM (Option Expr) := do
  if ← Meta.isDefEq p q then return some (← Meta.mkEqRefl p)
  let ty ← Meta.inferType p
  unless ← Meta.isDefEq ty (← Meta.inferType q) do return none
  if ← Meta.isDefEq ty (mkConst ``Int) then return ← arithmetic (mkIntEq p q)
  let (.app f a,.app g b) := (expose p,expose q) | return none
  let some head ← sameArguments f g | return none
  let some arg ← sameArguments a b | return none
  try return some (← Meta.mkAppM ``congr #[head,arg])
  catch _ => return none

/-- A learned mathematical fact can relate entire models (for example,
two sequences). Reuse it when arguments agree by calculation, without
asking the arithmetic solver to interpret the model itself. -/
def proveFact (goal : Expr) : MetaM (Option Expr) := do
  if let some h ← arithmetic goal then return some h
  let head := (expose goal).getAppFn
  for decl in ← getLCtx do
    if decl.isImplementationDetail || (expose decl.type).getAppFn != head then continue
    if let some eq ← sameArguments decl.type goal then
      return some (← Meta.mkAppM ``Eq.mp #[eq,decl.toExpr])
  return none

structure Rule where
  id : Svr.Spec.Member
  term : Expr
  premises : List Expr
  input : Expr
  output : Expr

private partial def splitType (ty : Expr) (ps : List Expr) :
    MetaM (List Expr × Expr × Expr) := do
  let ty := expose ty
  if ty.isAppOfArity ``Alaya.BI.entails 4 then
    return (ps.reverse,ty.appFn!.appArg!,ty.appArg!)
  if ty.isAppOfArity ``Alaya.Logic.implies 2 then
    return ← splitType ty.appArg! (ty.appFn!.appArg! :: ps)
  if let .forallE _ p q _ := ty then
    unless !q.hasLooseBVars && (← Meta.isProp p) do throwError "expected mathematical premises"
    return ← splitType q (p :: ps)
  throwError "expected an entailment, found {ty}"

def instantiate (t : Task) (ctx : Context) (args : Array Expr)
    (rules : List Svr.Spec.Member) : MetaM (List Rule) :=
  rules.mapM fun id => do
    let some name := t.lib.rules.lookup id | throwError "unresolved proof rule {id.name}"
    let term := ctx.law name args
    try
      Meta.check term
      let (premises,p,q) ← splitType (← Meta.inferType term) []
      return ⟨id,term,premises,p,q⟩
    catch ex =>
      throwError "cannot instantiate {id.owner}::{id.name} at this assertion\n{ex.toMessageData}"

def Rule.discharge (r : Rule) : MetaM (Option Expr) := do
  let mut proof := r.term
  for p in r.premises do
    let some h ← proveFact p | return none
    proof := mkApp proof h
  return some proof

end Svr.Verification.Assertions
