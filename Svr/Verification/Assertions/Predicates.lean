import Svr.Verification.Assertions.Graph
import Svr.Verification.Specification
import Alaya.BI.Focus

/-! The type of a ghost is the domain of the corresponding parameter of
an exported function. Application and type inference finish before any
attempt at proving the entailment. No names supplied by the Rust source
select a Lean constant, tactic or unverified definition. -/
namespace Svr.Verification.Assertions
open Lean Svr.Rust Svr.Semantics Svr.Logic.Spatial Svr.VC

abbrev Application := Svr.Spec.Use Nat Scalar
abbrev Bindings := List (String × Expr)
abbrev Scope := Nat → Expr

structure Context extends Alaya.BI.Mode where
  cells : Expr
  seed : Expr
  ghosts : Bindings

def withContext {α : Type} (ghosts : Bindings) (k : Context → MetaM α) : MetaM α :=
  Meta.withLocalDeclD `A (mkSort .one) fun a =>
  Meta.withLocalDecl `b .instImplicit (mkApp (mkConst ``Noel.BI) a) fun b =>
  Meta.withLocalDeclD `cell (mkApp (mkConst ``Cells) a) fun cells =>
  Meta.withLocalDeclD `seed (mkConst ``Values) fun seed =>
    k ⟨⟨a,b⟩,cells,seed,ghosts⟩

def withBindings {α : Type} [Inhabited α] (vars : Bindings) (k : Bindings → MetaM α) : MetaM α :=
  Meta.withLocalDeclsD (vars.toArray.map fun (n,t) => (Name.mkSimple n,fun _ => pure t)) fun xs =>
    k ((vars.map Prod.fst).zip xs.toList)

def vals (s : Expr) : Scope := fun i => mkApp2 (mkConst ``Values.get) s (mkNatLit i)

def Context.input (ctx : Context) (sg : Svr.Rust.Signature) : Scope :=
  fun i => vals ctx.seed (sg.order[i]?.getD i)

def math (s : Scope) : Scalar → Expr
  | .slot i => s i
  | .num v => toExpr v
  | .bin op a b => mkApp3 (mkConst ``Op.apply) (math s a) (math s b) (toExpr op)

structure Library where
  functions : List (Svr.Spec.Member × Expr)
  rules : List (Svr.Spec.Member × Name)

def declarations (basis : Alaya.Language.Basis) (imports : Imports) (base : Name)
    (sites : List Annotation) (steps : List VC.Step := []) :
    MetaM Library := do
  let mut functions := []
  let mut rules := []
  let localUses := steps.filterMap fun
    | .checkpoint f rs => some ([f],rs)
    | _ => none
  for (uses,names) in sites.map (fun a => (a.applications,a.rules)) ++ localUses do
    for f in uses do
      if functions.any (fun entry : Svr.Spec.Member × Expr => entry.1 == f.fn) then continue
      let term ← exportedDefinition basis imports f.fn.owner f.fn.name
        ((base ++ `meaning).num functions.length)
      functions := (f.fn,term) :: functions
    unless names.Nodup do throwError "duplicate rule in spatial assertion"
    for rule in names do
      if rules.any (fun entry : Svr.Spec.Member × Name => entry.1 == rule) then continue
      let (_,checked) ← exported imports rule.owner rule.name
      rules := (rule,checked.theoremName) :: rules
  return ⟨functions,rules⟩

def library (basis : Alaya.Language.Basis) (imports : Imports) (base : Name) (g : Graph) :
    MetaM Library :=
  declarations basis imports base (g.rows.toList.filterMap (·.info.marks.predicate))
    (g.rows.toList.flatMap (·.info.marks.steps))

def Library.function (lib : Library) (id : Svr.Spec.Member) : MetaM Expr := do
  let some fn := lib.functions.lookup id | throwError "missing exported definition {id.owner}::{id.name}"
  return fn

/-- Require a fresh name and determine its type without guessing an
inhabitant. Multiple uses in the same or another assertion are checked
again by ordinary function application. -/
def Library.binders (lib : Library) (names : List String) (app : Application) :
    MetaM Bindings := do
  unless names.Nodup && names.all (!·.isEmpty) do throwError "expected fresh ghost names"
  withContext [] fun c => do
    let f := mkApp2 (← lib.function app.fn) c.carrier c.bi
    Meta.check f
    let domains ← Meta.forallBoundedTelescope (← Meta.inferType f) (some app.args.length)
        (whnfType := true) fun args ret => do
      unless args.size == app.args.length && (← Meta.isDefEq ret c.carrier) do
        throwError "wrong arity or result of {app.fn.name}, expected an IProp"
      args.mapM Meta.inferType
    names.mapM fun name => do
      let some i := app.args.findIdx? (fun
        | .ghost n => n == name
        | _ => false)
        | throwError "ghost '{name}' is absent from {app.fn.name}"
      let some type := domains[i]? | throwError "missing ghost type"
      if type.hasFVar || type.hasMVar then
        throwError "ghost '{name}' requires a closed mathematical type"
      return (name,type)

def Context.arguments (ctx : Context) (sg : Svr.Rust.Signature) (s : Scope)
    (app : Application) (result : Option Scope := none) : MetaM (Array Expr) := do
  app.args.toArray.mapM fun arg => do
    match arg with
    | .buffer ty =>
      return mkLambda `base .default (mkConst ``Int)
        (mkApp ctx.cells (mkApp2 (mkConst ``CellPath.buffer) (mkBVar 0) (toExpr ty)))
    | .array ty =>
      let int := mkConst ``Int
      let list := mkApp (mkConst ``List [.zero]) int
      let path := mkApp2 (mkConst ``CellPath.array) (toExpr ty) (mkBVar 0)
      return mkLambda `base .default int (mkLambda `capacity .default int
        (mkLambda `values .default list (mkApp3 ctx.cells path (mkBVar 2) (mkBVar 1))))
    | .allocation ty => return mkApp ctx.cells (toExpr (CellPath.allocation ty))
    | .member off ty => return mkApp ctx.cells (toExpr (CellPath.member off ty))
    | .cells i => return mkApp ctx.cells (toExpr (CellPath.slice i))
    | .length i => return ctx.input sg i
    | .value t => return math s t
    | .unwound =>
      let some r := result | throwError "unwound() outside a postcondition"
      unless sg.mayUnwind do throwError "unwound() requires may_unwind"
      return r 0
    | .resultOrZero field =>
      let some r := result | throwError "result_or_zero() outside a postcondition"
      let i := field.getD 0 + 1
      unless sg.mayUnwind && i < sg.resultWidth && (field.isSome || sg.resultWidth == 2) do
        throwError "invalid may_unwind result field"
      return r i
    | .resultField i =>
      let some v := result | throwError "result outside a postcondition"
      unless i < sg.resultWidth do throwError "invalid result field"
      return v i
    | .result =>
      let some v := result | throwError "result outside a postcondition"
      return v 0
    | .finalValue t =>
      let some out := result | throwError "final_value requires a postcondition"
      -- At function entry the borrowed fields occupy the first slots in
      -- Signature.order. The ABI returns them after the by-value result.
      let .slot i := t | throwError "final_value requires a borrowed field"
      unless i < sg.tail.length do throwError "final_value requires a borrowed field"
      return out (sg.resultWidth + i)
    | .ghost name =>
      let some v := ctx.ghosts.lookup name | throwError "unbound ghost or Rust local '{name}'"
      return v

def predicate (lib : Library) (ctx : Context) (app : Application) (args : Array Expr)
    (rank := false) : MetaM Expr := do
  let fn ← lib.function app.fn
  let term := mkAppN (if rank then fn else mkApp2 fn ctx.carrier ctx.bi) args
  let type := if rank then mkConst ``Nat else ctx.carrier
  try
    Meta.check term
    unless ← Meta.isDefEq (← Meta.inferType term) type do failure
  catch _ =>
    throwError "ill-typed application of {app.fn.owner}::{app.fn.name}, expected {type}"
  return term

/-- Normal form used during search. The actual contract always uses
`PublicSpec` and `Declaration.restrict`. The full-VC proof checks the
slot substitution by definitional equality. -/
def formula (s : Scope) : Svr.Spec.SpatialFormula → Expr
  | .emp | .own _ => mkConst ``True
  | .pure e => mkIntEq (math s e) (mkIntLit 1)
  | .pointsTo i e => mkIntEq (s i) (math s e)
  | .existsAt _ p => formula s p
  | .sep p q => mkAnd (formula s p) (formula s q)
  | .either p q => mkOr (formula s p) (formula s q)

structure Constraints where
  publicSpec : Expr
  pre : Expr
  post : Expr

private def claims (bindings : Svr.Spec.Clause.Bindings) (cs : List Svr.Spec.Clause)
    (s : Scope) : MetaM Expr := do
  let (plain,view) ← partition cs
  let mut p := mkConst ``True
  for c in plain.reverse do
    p := mkAnd (← c.proposition bindings (math s)) p
  if let some f := view then p := mkAnd p (formula s f)
  return p

def projectFields (bindings : Svr.Spec.Clause.Bindings) (sg : Svr.Rust.Signature)
    (pre post : List Svr.Spec.Clause) (spec : Expr) : MetaM Constraints :=
  Meta.withLocalDeclD `s (mkConst ``Values) fun s =>
  Meta.withLocalDeclD `r (mkConst ``Values) fun r => do
    let input ← Meta.mkLambdaFVars #[s] (← claims bindings pre (vals s))
    let slots := fun i => if i < sg.inputs.length then vals s i else vals r (i-sg.inputs.length)
    let output ← Meta.mkLambdaFVars #[s,r] (← claims bindings post slots)
    return ⟨spec,input,output⟩

def fieldsFor (bindings : Svr.Spec.Clause.Bindings) (sg : Svr.Rust.Signature)
    (pre post : List Svr.Spec.Clause) (mode : Svr.Spec.Correctness) : MetaM (Option Constraints) := do
  if pre.isEmpty && post.isEmpty && sg.frozen.isEmpty then return none
  let spec ← specification bindings sg pre post mode
  return some (← projectFields bindings sg pre (postconditions sg post) spec)

def Context.restrict (ctx : Context) (fields : Option Constraints) (goal : Expr)
    (out : Option Expr := none) (normalized := true) : Expr := Id.run do
  let some fields := fields | return goal
  let claim := match out,normalized with
    | none,true => (mkApp fields.pre ctx.seed).headBeta
    | some r,true => (mkApp2 fields.post ctx.seed r).headBeta
    | none,false => mkApp2 (mkConst ``Svr.Spec.PublicSpec.inputClaims) fields.publicSpec ctx.seed
    | some r,false => mkApp3 (mkConst ``Svr.Spec.PublicSpec.outputClaims) fields.publicSpec ctx.seed r
  return ctx.sep (ctx.law ``Alaya.BI.emptyFact #[claim]) goal

def parameters (lib : Library) (sg : Svr.Rust.Signature) (claim : Option Annotation) :
    MetaM (Bindings × Option Application × Option Application) := do
  if let some a := claim then
    let .contract names pre post := a.claim | throwError "expected a function contract"
    return (← lib.binders names pre, some pre, some post)
  return (sg.heapInputs.map fun (i,_) => (s!"payload{i}",mkConst ``Int), none, none)

private def owners (ctx : Context) (s : Scope) (slots : List (Nat × Bool × ScalarType))
    (values : List Expr) : MetaM Expr := do
  unless slots.length == values.length do throwError "missing ownership parameter"
  let mut chunks := []
  for ((i,nullable,ty),z) in slots.zip values do
    let key := s i
    let token := mkApp3 ctx.cells (toExpr (CellPath.allocation ty)) key (mkIntLit 0)
    let bytes := mkApp3 ctx.cells (toExpr (CellPath.member 0 ty)) key z
    let owned := ctx.sep token bytes
    let claim ← if nullable then
        Meta.mkAppM ``ite #[mkIntEq key (mkIntLit 0),ctx.emp,owned]
      else pure owned
    chunks := claim :: chunks
  let first :: rest := chunks | return ctx.emp
  return rest.foldl (fun r p => ctx.sep p r) first

def inputClaim (ctx : Context) (sg : Svr.Rust.Signature) : MetaM Expr :=
  owners ctx (vals ctx.seed) sg.heapInputs (ctx.ghosts.map Prod.snd)

/-- Hide the final payload values while transferring all ownership.
The witnesses are still required at each actual return. -/
def outputClaim (ctx : Context) (sg : Svr.Rust.Signature) (out : Expr) : MetaM Expr := do
  let vars := sg.heapOutputs.toArray.map fun (j,_) =>
    (Name.mkSimple s!"final{j}",fun _ => pure (mkConst ``Int))
  Meta.withLocalDeclsD vars fun zs => do
    let mut body ← owners ctx (vals out) sg.heapOutputs zs.toList
    for z in zs.reverse do
      body := ctx.quantified ``Alaya.BI.existsOf (mkConst ``Int) #[← Meta.mkLambdaFVars #[z] body]
    return body

def contract (lib : Library) (sg : Svr.Rust.Signature) (pre post : Option Application)
    (args : Bindings) (fields : Option Constraints := none) (normalized := false) : MetaM Expr :=
  withContext args fun ctx => do
    let input := ctx.input sg
    let ps := #[ctx.cells,ctx.seed]
    let pre ← match pre with
      | some p => do predicate lib ctx p (← ctx.arguments sg input p)
      | none => inputClaim ctx sg
    let post ← Meta.withLocalDeclD `out (mkConst ``Values) fun out => do
      let term ← match post with
        | some p => do predicate lib ctx p (← ctx.arguments sg input p (some (vals out)))
        | none => outputClaim ctx sg out
      Meta.mkLambdaFVars (ps.push out) (ctx.restrict fields term (some out) normalized)
    let conditions := mkApp3 (mkConst ``Conditions.mk) ctx.carrier (← Meta.mkLambdaFVars ps (ctx.restrict fields pre none normalized)) post
    Meta.mkLambdaFVars #[ctx.carrier,ctx.bi] conditions

end Svr.Verification.Assertions
