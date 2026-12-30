import Svr.Verification.Assertions.Rules

/-! Infer mathematical arguments by matching the requested resources.
This stage never proves the required precondition. A later derivation
establishes it and the continuation under the actual returned resources. -/
namespace Svr.Verification.Assertions
open Lean Svr.Semantics Svr.Logic.Spatial Svr.VC Alaya.BI

private partial def unknown (ty : Expr) : MetaM Expr := do
  if ty.isConstOf ``Unit then return mkConst ``Unit.unit
  if ty.isAppOfArity ``Prod 2 then
    let (x,y) := (ty.appFn!.appArg!,ty.appArg!)
    return mkApp4 (mkConst ``Prod.mk [0,0]) x y (← unknown x) (← unknown y)
  Meta.mkFreshExprMVar ty

private partial def resources (p : Expr) : Expr :=
  let p := expose p
  if p.isAppOfArity ``Alaya.BI.sep 4 && (expose p.appFn!.appArg!).isAppOfArity ``emptyFact 3
  then resources p.appArg! else p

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
  let target := resources pre
  let some part ← c.select p target
    | throwError "cannot satisfy the spatial precondition of {slot}\nneed {target}\nhave {p}"
  let index ← instantiateMVars g
  if index.hasMVar then throwError "cannot infer the mathematical arguments of {slot} from {p}"
  let part : Mode.Selection := ⟨← instantiateMVars part.selected,← instantiateMVars part.frame,
    ← instantiateMVars part.proof⟩
  let obs ← Meta.withLocalDeclD `result (mkConst ``Values) fun r => do
    let slots := decl.signature.outputs.zipIdx.map (fun (ty,i) => (ty,vals r i))
    let len ← Meta.mkAppM ``List.length #[mkApp (mkConst ``Values.data) r]
    Meta.mkLambdaFVars #[r] (mkAnd (bounds slots) (mkNatEq len (mkNatLit slots.length)))
  return ⟨index,← instantiateMVars pre,← instantiateMVars post,part,obs⟩

end Svr.Verification.Assertions
