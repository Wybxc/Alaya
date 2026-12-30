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
  let target := c.footprint pre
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
