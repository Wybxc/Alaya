import Svr.VC.Plan
import Svr.Verification.Evidence
import Svr.VC.Soundness

/-! Reify a candidate plan as kernel-checkable constructors. A successful
host computation alone cannot populate any of the equality premises. -/
namespace Svr.Verification
open Lean Alaya Svr.VC Svr.Semantics Svr.Spec
open Svr.Logic.Spatial (Scope)

def defineChecked (name : Name) (value : Expr) : MetaM Expr := do
  let type ← Meta.inferType value
  try
    Language.addChecked (.defnDecl {name, levelParams := [], type, value, hints := .abbrev, safety := .safe})
  catch e => throwError "checking definition {name}\n{e.toMessageData}"
  enableRealizationsForConst name
  return mkConst name

def proveChecked (name : Name) (type value : Expr) : MetaM Expr := do
  if value.hasMVar || value.hasSorry || type.hasMVar || type.hasSorry then
    throwError "a verification condition is not proved"
  try Language.addChecked (.thmDecl {name, levelParams := [], type, value})
  catch e => throwError "checking theorem {name}\n{e.toMessageData}"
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

private def withHeaders (source lib mode bound : Expr) (ctx : Headers) (k : Headers → MetaM Generated) :
    List (Nat × Site) → MetaM Generated
  | [] => k ctx
  | (index,site) :: rest =>
    Meta.withLocalDeclD `again (mkConst ``Condition) fun next =>
      Meta.withLocalDeclD `smaller (mkApp6 (mkConst ``Proves) source lib mode
          (mkApp (mkConst ``Scope.prior) bound) (toExpr site) next) fun proof =>
        withHeaders source lib mode bound (ctx.push ⟨index,toExpr site,0,next,proof⟩) k rest

/-- A recursive client is generic in the invocation bound of its slots.
Only these interface parameters and checked loop assumptions may escape a row. -/
private def parameters (lib : Expr) := (collectFVars {} lib).fvarIds.map mkFVar

private def closeDef (lib : Expr) (ctx : Headers) (name : Name) (body : Expr) : MetaM Expr := do
  let args := ((parameters lib) ++ ctx.map (·.back.need)).filter fun x => body.containsFVar x.fvarId!
  let decl ← defineChecked name (← Meta.mkLambdaFVars args body)
  return mkAppN decl args

private def closeProof (lib bound : Expr) (ctx : Headers) (name : Name) (type value : Expr) : MetaM Expr := do
  let mut args := (parameters lib).push bound
  for h in ctx do
    let x := h.back.need
    let p := h.back.proof
    if type.containsFVar x.fvarId! || value.containsFVar x.fvarId! || value.containsFVar p.fvarId! then
      args := args.push x
      if value.containsFVar p.fvarId! then args := args.push p
  let checked ← proveChecked name (← Meta.mkForallFVars args type) (← Meta.mkLambdaFVars args value)
  return mkAppN checked args

private def checkedRow (imports : Imports) (base : Name) (source lib mode bound : Expr) (size : Nat) (ctx : Headers)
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
  let mut proof := mkApp5 (mkConst ``Successors.nil) source lib mode bound frame
  for (edge, index) in (children.zip row.children).reverse do
    let some child := prior[index]? <|> (ctx.find? (·.index == index)).map Header.back
      | throwError "missing earlier row or loop hypothesis {index}"
    let guarded ← if index < prior.size then
        Meta.mkAppM ``Proves.restrict #[child.proof, mkApp (mkConst ``Scope.earlier) bound]
      else pure child.proof
    proof := mkAppN (mkConst ``Successors.cons) #[source, lib, mode, bound, frame, toExpr edge, toExpr es,
      child.site, child.need, ← Meta.mkListLit (mkConst ``Condition) ds,
      ← okRefl child.site, guarded, proof]
    rank := max rank child.rank
    es := edge :: es
    ds := child.need :: ds
  -- Rank is diagnostic metadata. The kernel checks each successor proof
  -- directly, and the program logic has no plan or path-length index.
  unless row.rank == rank + 1 do throwError "incorrect row rank"
  let conditions ← Meta.mkListLit (mkConst ``Condition) ds
  let pc := toExpr row.site.control.pc
  let need ← closeDef lib ctx (base ++ `vc) (mkApp6 (mkConst ``condition) mode lib (toExpr size) pc info conditions)
  let witness := mkAppN (mkConst ``Proves.row)
    #[source, lib, mode, bound, site, info, conditions, ← okRefl info,
      ← markerEvidence imports row.site.control.pc row.info.marks.steps, proof]
  let type := mkApp6 (mkConst ``Proves) source lib mode bound site need
  let checked ← closeProof lib bound ctx (base ++ `valid) type witness
  return ⟨site, row.rank, need, checked⟩

private def closeHeader (base : Name) (source lib mode bound : Expr) (ctx : Headers) (index : Nat)
    (hint : LoopHint) (body : Certificate) : MetaM Certificate := do
  let some header := ctx.find? (·.index == index) | throwError "missing induction hypothesis"
  let f ← Meta.mkLambdaFVars #[header.back.need] body.need
  -- Recheck this header at a smaller scope. Captured outer loop
  -- hypotheses can only be restricted, never reset to full strength.
  let proof ← Meta.withLocalDeclD `scope (mkConst ``Scope) fun small => do
    Meta.withLocalDeclD `sub (← Meta.mkAppM ``LE.le #[small,bound]) fun sub => do
      let premise := mkApp6 (mkConst ``Proves) source lib mode (mkApp (mkConst ``Scope.prior) small)
        body.site header.back.need
      Meta.withLocalDeclD `back premise fun back => do
        let mut term := body.proof.replaceFVars #[bound,header.back.proof] #[small,back]
        for outer in ctx do
          let h := outer.back.proof
          if term.containsFVar h.fvarId! then
            let weak ← Meta.mkAppM ``Proves.restrict #[h, ← Meta.mkAppM ``Scope.restrict #[sub]]
            term := term.replaceFVar h weak
        Meta.mkLambdaFVars #[small,sub,header.back.need,back] term
  let inv := mkApp (mkConst ``LoopHint.invariant) (toExpr hint)
  let rank := mkApp (mkConst ``LoopHint.variant) (toExpr hint)
  let view := toExpr hint.view
  let fit ← Meta.mkDecideProof (mkApp3 (mkConst ``Invariant.Fits) source body.site view)
  let need ← closeDef lib ctx (base ++ `invariant) (mkApp5 (mkConst ``cycleCondition) mode view inv rank f)
  let witness := mkAppN (mkConst ``Proves.loop) #[source,lib,mode,bound,body.site,view,fit,inv,rank,f,proof]
  let type := mkApp6 (mkConst ``Proves) source lib mode bound body.site need
  let checked ← closeProof lib bound ctx (base ++ `induction) type witness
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
def generate (imports : Imports) (base : Name) (source lib : Expr) (body : Body) (plan : Plan)
    (correctness : Correctness := .total) : MetaM Generated := do
  let headers := plan.rows.toList.zipIdx.filterMap fun (r,i) =>
    if r.loop.isSome then some (i,r.site) else none
  let mode := toExpr correctness
  Meta.withLocalDeclD `bound (mkConst ``Scope) fun bound =>
   withHeaders source lib mode bound #[] (fun ctx => do
    let mut prior := #[]
    let mut equations := #[]
    for row in plan.rows, n in [:plan.rows.size] do
      let name := (base ++ `row).num n
      let c ← checkedRow imports name source lib mode bound body.fields.length ctx prior row
      equations := equations.push c.need.getAppFn.constName!
      if let some hint := row.loop then
        let loop ← closeHeader name source lib mode bound ctx n hint c
        equations := equations.push loop.need.getAppFn.constName!
        prior := prior.push loop
      else
        prior := prior.push c
    let some root := prior.back? | throwError "empty plan"
    let full := mkApp (mkConst ``Scope.full) mode
    let root := {root with proof := root.proof.replaceFVar bound full}
    let params := parameters lib
    let closed ← Meta.mkLambdaFVars params root.proof
    if closed.hasFVar || (← Meta.mkLambdaFVars params root.need).hasFVar then
      throwError "cyclic MIR has an undischarged loop entry"
    -- A checked suffix is insufficient. Discharge all loop hypotheses
    -- and identify this proof with the actual entry site.
    let start := mkApp (mkConst ``entry) (mkApp (mkConst ``Source.body) source)
    let planType := mkApp6 (mkConst ``Proves) source lib mode full start root.need
    let proof ← proveChecked (base ++ `plan) (← Meta.mkForallFVars params planType) closed
    return ⟨{root with proof := mkAppN proof params}, equations ++ (← layoutFacts base (body.cfg.signature :: body.imports) body.fields)⟩) headers

end Svr.Verification
