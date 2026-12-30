import Svr.VC.Plan
import Svr.Verification.Evidence
import Svr.VC.Soundness

/-! Reify a candidate plan as kernel-checkable constructors. A successful
host computation alone cannot populate any of the equality premises. -/
namespace Svr.Verification
open Lean Alaya Svr.VC Svr.Semantics Svr.Spec

def defineChecked (name : Name) (value : Expr) : MetaM Expr := do
  let type ← Meta.inferType value
  Language.addChecked (.defnDecl {name, levelParams := [], type, value, hints := .abbrev, safety := .safe})
  enableRealizationsForConst name
  return mkConst name

def proveChecked (name : Name) (type value : Expr) : MetaM Expr := do
  if value.hasMVar || value.hasSorry || type.hasMVar || type.hasSorry then
    throwError "a verification condition is not proved"
  Language.addChecked (.thmDecl {name, levelParams := [], type, value})
  return mkConst name

def okRefl (value : Expr) : MetaM Expr := do
  let type ← Meta.inferType value
  Meta.mkEqRefl (mkApp3 (mkConst ``Except.ok [0,0]) (mkConst ``String) type value)

structure Certificate where
  site : Expr
  rank : Nat
  need : Expr
  proof : Expr

structure Generated where
  root : Certificate
  equations : Array Name

/-- While checking a loop body, a use of the header is a parameter
paired with the corresponding open proof. Only `Proves.loop` can
discharge a parameter, by generating invariant and decrease obligations. -/
private structure Header where
  index : Nat
  back : Certificate

private abbrev Headers := Array Header

private def withHeaders (source lib : Expr) (ctx : Headers) (k : Headers → MetaM Generated) :
    List (Nat × Site) → MetaM Generated
  | [] => k ctx
  | (index,site) :: rest =>
    Meta.withLocalDeclD `again (mkConst ``Condition) fun next =>
      Meta.withLocalDeclD `smaller (mkApp4 (mkConst ``Proves) source lib (toExpr site) next) fun proof =>
        withHeaders source lib (ctx.push ⟨index,toExpr site,0,next,proof⟩) k rest

private def closeDef (ctx : Headers) (name : Name) (body : Expr) : MetaM Expr := do
  let args := (ctx.map (·.back.need)).filter fun x => body.containsFVar x.fvarId!
  let decl ← defineChecked name (← Meta.mkLambdaFVars args body)
  return mkAppN decl args

private def closeProof (ctx : Headers) (name : Name) (type value : Expr) : MetaM Expr := do
  let mut args := #[]
  for h in ctx do
    let x := h.back.need
    let p := h.back.proof
    if type.containsFVar x.fvarId! || value.containsFVar x.fvarId! || value.containsFVar p.fvarId! then
      args := args.push x
      if value.containsFVar p.fvarId! then args := args.push p
  let checked ← proveChecked name (← Meta.mkForallFVars args type) (← Meta.mkLambdaFVars args value)
  return mkAppN checked args

private def checkedRow (imports : Imports) (base : Name) (source lib : Expr) (size : Nat) (ctx : Headers)
    (prior : Array Certificate) (row : Row) :
    MetaM Certificate := do
  let site := toExpr row.site
  let info := toExpr row.info
  let frame := toExpr row.info.after
  let children := edges row.info.action
  unless children.length == row.children.length do throwError "wrong successor count"
  let mut es : List Edge := []
  let mut ds : List Expr := []
  let mut rank := 0
  let mut proof := mkApp3 (mkConst ``Successors.nil) source lib frame
  for (edge, index) in (children.zip row.children).reverse do
    let some child := prior[index]? <|> (ctx.find? (·.index == index)).map Header.back
      | throwError "missing earlier row or loop hypothesis {index}"
    proof := mkAppN (mkConst ``Successors.cons) #[source, lib, frame, toExpr edge, toExpr es,
      child.site, child.need, ← Meta.mkListLit (mkConst ``Condition) ds,
      ← okRefl child.site, child.proof, proof]
    rank := max rank child.rank
    es := edge :: es
    ds := child.need :: ds
  -- Rank is diagnostic metadata. The kernel checks each successor proof
  -- directly, and the program logic has no plan or path-length index.
  unless row.rank == rank + 1 do throwError "incorrect row rank"
  let conditions ← Meta.mkListLit (mkConst ``Condition) ds
  let pc := toExpr row.site.control.pc
  let need ← closeDef ctx (base ++ `vc) (mkApp5 (mkConst ``condition) lib (toExpr size) pc info conditions)
  let witness := mkAppN (mkConst ``Proves.row)
    #[source, lib, site, info, conditions, ← okRefl info,
      ← markerEvidence imports row.site.control.pc row.info.marks.steps, proof]
  let type := mkApp4 (mkConst ``Proves) source lib site need
  let checked ← closeProof ctx (base ++ `valid) type witness
  return ⟨site, row.rank, need, checked⟩

private def closeHeader (base : Name) (source lib : Expr) (ctx : Headers) (index : Nat)
    (hint : LoopHint) (body : Certificate) : MetaM Certificate := do
  let some header := ctx.find? (·.index == index) | throwError "missing induction hypothesis"
  let f ← Meta.mkLambdaFVars #[header.back.need] body.need
  let proof ← Meta.mkLambdaFVars #[header.back.need,header.back.proof] body.proof
  let inv := mkApp (mkConst ``LoopHint.invariant) (toExpr hint)
  let rank := mkApp (mkConst ``LoopHint.variant) (toExpr hint)
  let view := toExpr hint.view
  let fit ← Meta.mkDecideProof (mkApp3 (mkConst ``Invariant.Fits) source body.site view)
  let need ← closeDef ctx (base ++ `invariant) (mkApp4 (mkConst ``cycleCondition) view inv rank f)
  let witness := mkAppN (mkConst ``Proves.loop) #[source,lib,body.site,view,fit,inv,rank,f,proof]
  let type := mkApp4 (mkConst ``Proves) source lib body.site need
  let checked ← closeProof ctx (base ++ `induction) type witness
  return {body with need,proof := checked}

/-- Closed computations over a signature do not depend on observations.
Publish their normal forms as kernel-checked equalities so the arithmetic
solver never has to traverse a Rust layout. -/
def layoutFacts (base : Name) (sigs : List Svr.Rust.Signature)
    (fields : List Svr.Rust.ScalarType := []) : MetaM (Array Name) := do
  let mut eqs : Array (Expr × Expr) := #[]
  for sg in sigs.eraseDups do
    let app := fun name => mkApp (mkConst name) (toExpr sg)
    eqs := eqs ++ #[(app ``Svr.Rust.Signature.inputs, toExpr sg.inputs),
      (app ``Svr.Rust.Signature.outputs, toExpr sg.outputs),
      (app ``Svr.Rust.Signature.order, toExpr sg.order),
      (app ``Svr.Rust.Signature.resultChoices, toExpr sg.resultChoices),
      (app ``Svr.Rust.Signature.resultWidth, toExpr sg.resultWidth)]
  for ty in (fields ++ sigs.flatMap (fun sg => sg.inputs ++ sg.outputs)).eraseDups do
    let app := fun name => mkApp (mkConst name) (toExpr ty)
    eqs := eqs ++ #[(app ``Svr.Rust.ScalarType.lo, toExpr ty.lo),
      (app ``Svr.Rust.ScalarType.hi, toExpr ty.hi)]
  let mut facts := #[]
  for (lhs,rhs) in eqs, j in [:eqs.size] do
    let thm ← proveChecked (((base ++ `layout).num j) ++ `eq) (← Meta.mkEq lhs rhs) (← Meta.mkEqRefl rhs)
    facts := facts.push thm.constName!
  return facts

/-- Row declarations are shared by all predecessors. No dependency points
at an implementation. The only external parameter is the public interface. -/
def generate (imports : Imports) (base : Name) (source lib : Expr) (body : Body) (plan : Plan) : MetaM Generated := do
  let headers := plan.rows.toList.zipIdx.filterMap fun (r,i) =>
    if r.loop.isSome then some (i,r.site) else none
  withHeaders source lib #[] (fun ctx => do
    let mut prior := #[]
    let mut equations := #[]
    for row in plan.rows, n in [:plan.rows.size] do
      let name := (base ++ `row).num n
      let c ← checkedRow imports name source lib body.fields.length ctx prior row
      equations := equations.push c.need.getAppFn.constName!
      if let some hint := row.loop then
        let loop ← closeHeader name source lib ctx n hint c
        equations := equations.push loop.need.getAppFn.constName!
        prior := prior.push loop
      else
        prior := prior.push c
    let some root := prior.back? | throwError "empty plan"
    if root.proof.hasFVar || root.need.hasFVar then
      throwError "cyclic MIR has an undischarged loop entry"
    -- A checked suffix is insufficient. Discharge all loop hypotheses
    -- and identify this proof with the actual entry site.
    let start := mkApp (mkConst ``entry) (mkApp (mkConst ``Source.body) source)
    let planType := mkApp4 (mkConst ``Proves) source lib start root.need
    let proof ← proveChecked (base ++ `plan) planType root.proof
    return ⟨{root with proof}, equations ++ (← layoutFacts base (body.cfg.signature :: body.imports) body.fields)⟩) headers

end Svr.Verification
