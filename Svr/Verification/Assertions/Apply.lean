import Svr.Verification.Assertions.Rules

/-! Infer mathematical arguments by matching the requested resources.
This stage never proves the required precondition. A later derivation
establishes it and the continuation under the actual returned resources. -/
namespace Svr.Verification.Assertions
open Lean Svr.Semantics Svr.Logic.Spatial Svr.VC Alaya.BI

private partial def unknown (ty : Expr) : MetaM Expr := do
  if ← Meta.isDefEq ty (mkConst ``Unit) then return mkConst ``Unit.unit
  if ty.isAppOfArity ``Prod 2 then
    let (x,y) := (ty.appFn!.appArg!,ty.appArg!)
    return mkApp4 (mkConst ``Prod.mk [0,0]) x y (← unknown x) (← unknown y)
  Meta.mkFreshExprMVar ty

/-- Specialize only those conditional resources whose tags are already
proved. The returned entailment restores the declared assertion, including
conditions nested inside a product. -/
partial def specialize? (c : Context) (goal : Expr) : MetaM (Option (Expr × Expr)) := do
  let q := expose goal
  if q.isAppOfArity ``ite 5 then
    let a := q.getAppArgs
    let (test,yes,no) := (a[1]!,a[3]!,a[4]!)
    if test.hasMVar then return none
    if let some h ← arithmetic test then
      return some (yes,c.law ``Resource.takeYes #[yes,no,test,a[2]!,h])
    if let some h ← arithmetic (mkNot test) then
      return some (no,c.law ``Resource.takeNo #[yes,no,test,a[2]!,h])
  if q.isAppOfArity ``Alaya.BI.sep 4 then
    let (l,r) := (q.appFn!.appArg!,q.appArg!)
    let left ← specialize? c l
    let right ← specialize? c r
    if left.isNone && right.isNone then return none
    let (x,hx) := left.getD (l,c.refl l)
    let (y,hy) := right.getD (r,c.refl r)
    return some (c.sep x y,c.law ``Alaya.BI.mono #[x,l,y,r,hx,hy])
  return none

private def reduceProjections (remaining : Expr) : MetaM Expr := do
  -- A projection out of a tuple must not keep its absent siblings alive.
  Core.transform (← instantiateMVars remaining) (post := fun e => do
    if let .proj ``Prod i pair := e then
      if pair.isAppOfArity ``Prod.mk 4 then return .done pair.getAppArgs[i+2]!
    return .done e)

/-- A ghost can be fixed by an equality in the precondition without
occurring in its footprint. Use only bare unknowns and known values.
The caller must still establish every equality in the original assertion. -/
def inferEqualities (term remaining : Expr) : MetaM Unit := do
  let mut holes ← Meta.getMVars term
  if holes.isEmpty then return
  let remaining ← reduceProjections remaining
  for _ in [:holes.size] do
    visit holes remaining
    let pending ← Meta.getMVars term
    if pending.size == holes.size then break
    holes := pending
where
  visit (holes : Array MVarId) (e : Expr) : MetaM Unit := do
    let a := expose e
    if a.isAppOfArity ``Alaya.BI.sep 4 || a.isAppOfArity ``And 2 then
      visit holes a.appFn!.appArg!
      visit holes a.appArg!
    else if a.isAppOfArity ``Alaya.BI.emptyFact 3 then
      visit holes a.appArg!
    else if a.isAppOfArity ``Eq 3 then
      let x ← instantiateMVars a.appFn!.appArg!
      let y ← instantiateMVars a.appArg!
      if x.hasMVar != y.hasMVar then
        let (hole,value) := if x.hasMVar then (x,y) else (y,x)
        let .mvar m ← Meta.whnf hole | return
        if holes.contains m then discard <| Meta.isDefEq hole value
  partial_fixpoint

/-- A missing branch may hide a payload binder completely. Instantiate
only unused integer variables and replay the full proof with that term. -/
def fillAbsent (term remaining : Expr) : MetaM Unit := do
  let visible ← reduceProjections remaining
  let needed ← Meta.getMVars visible
  for m in ← Meta.getMVars term do
    if !needed.contains m && (← Meta.isDefEq (← m.getType) (mkConst ``Int)) then
      m.assign (mkIntLit 0)

structure Instance where
  index : Expr
  input : Expr
  output : Expr
  part : Mode.Selection
  observed : Expr

inductive ScopeOfProof where
  | body (task : Task)
  | contract (slot : Slot)

def ScopeOfProof.slots : ScopeOfProof → List Slot
  | .body t => t.graph.slots
  | .contract p => [p]

def instantiateSpec (c : Context) (slot g views input : Expr) : MetaM (Expr × Expr) := do
  let api ← Meta.whnf (mkApp4 (mkConst ``Resource.Procedure.family) slot g c.carrier c.bi)
  unless api.isAppOfArity ``Conditions.mk 3 do throwError "invalid procedure contract"
  let pre := expose (mkApp2 api.appFn!.appArg! views input)
  let post := mkApp2 api.appArg! views input
  return (pre,post)

def inferInstanceFor (env : ScopeOfProof) (c : Context) (p slot views input : Expr)
    (known : Option Expr) : MetaM Instance := do
  let some decl := env.slots.find? (·.term == slot) | throwError "no such public slot"
  let g ← match known with
    | some x => pure x
    | none => unknown (← Meta.whnf (mkApp (mkConst ``Resource.Procedure.Ghost) slot))
  let (pre,post) ← instantiateSpec c slot g views input
  let narrowed ← specialize? c pre
  let projected := (narrowed.map Prod.fst).getD pre
  let target := c.footprint projected
  let some part ← c.select p target (some sameArguments)
    | throwError "cannot satisfy the spatial precondition of {slot}\nneed {target}\nhave {p}"
  if known.isNone then
    inferEqualities g projected
    if narrowed.isSome then fillAbsent g projected
  let index ← instantiateMVars g
  if index.hasMVar then throwError "cannot infer the mathematical arguments of {slot} from {p}"
  let part : Mode.Selection := ⟨← instantiateMVars part.selected,← instantiateMVars part.frame,
    ← instantiateMVars part.proof⟩
  let obs ← Meta.withLocalDeclD `result (mkConst ``Values) fun r => do
    let slots := decl.signature.outputs.zipIdx.map (fun (ty,i) => (ty,vals r i))
    let len ← Meta.mkAppM ``List.length #[mkApp (mkConst ``Values.data) r]
    Meta.mkLambdaFVars #[r] (observed decl.signature (bounds slots)
      (mkNatEq len (mkNatLit slots.length)) (vals r 0))
  return ⟨index,← instantiateMVars pre,← instantiateMVars post,part,obs⟩

/-- Infer a provider index from the same resources used for an ordinary
invocation. The map must work before the call, for every model and input.
Parameters mentioned only in pure facts can also use the identity map
when the types agree. Either candidate still needs a refinement proof. -/
def inferIndex (c : Context) (actual : Slot) (g p : Expr) : MetaM Expr := do
  let state ← saveState
  let inferred ← try
    let data ← inferInstanceFor (.contract actual) c p actual.term c.cells c.seed none
    let index ← Meta.mkLambdaFVars #[g] data.index
    pure (if index.hasFVar || index.hasMVar then none else some index)
  catch _ => pure none
  state.restore
  if let some index := inferred then return index
  let ty ← Meta.inferType g
  unless ← Meta.isDefEq ty (mkApp (mkConst ``Resource.Procedure.Ghost) actual.term) do
    throwError "cannot infer the provider's ghost parameters from the promised resources"
  return mkLambda `g .default ty (.bvar 0)

end Svr.Verification.Assertions
