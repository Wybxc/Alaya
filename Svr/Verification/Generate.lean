import Svr.VC.Plan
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

private def checkedRow (base : Name) (source lib : Expr) (size : Nat) (prior : Array Certificate) (row : Row) :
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
    let some child := prior[index]? | throwError "missing earlier row {index}"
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
  let need ← defineChecked (base ++ `vc) (mkApp5 (mkConst ``condition) lib (toExpr size) pc info conditions)
  let witness := mkAppN (mkConst ``Proves.row)
    #[source, lib, site, info, conditions, ← okRefl info, proof]
  let type := mkApp4 (mkConst ``Proves) source lib site need
  let checked ← proveChecked (base ++ `valid) type witness
  return ⟨site, row.rank, need, checked⟩

/-- Closed computations over a signature do not depend on observations.
Publish their normal forms as kernel-checked equalities so the arithmetic
solver never has to traverse a Rust layout. -/
private def layoutFacts (base : Name) (b : Body) : MetaM (Array Name) := do
  let sigs := b.cfg.signature :: b.imports
  let mut eqs : Array (Expr × Expr) := #[]
  for sg in sigs.eraseDups do
    let app := fun name => mkApp (mkConst name) (toExpr sg)
    eqs := eqs ++ #[(app ``Svr.Rust.Signature.inputs, toExpr sg.inputs),
      (app ``Svr.Rust.Signature.outputs, toExpr sg.outputs),
      (app ``Svr.Rust.Signature.order, toExpr sg.order),
      (app ``Svr.Rust.Signature.resultChoices, toExpr sg.resultChoices),
      (app ``Svr.Rust.Signature.resultWidth, toExpr sg.resultWidth)]
  for ty in (b.fields ++ sigs.flatMap (fun sg => sg.inputs ++ sg.outputs)).eraseDups do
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
def generate (base : Name) (source lib : Expr) (body : Body) (plan : Plan) : MetaM Generated := do
  let mut prior := #[]
  for row in plan.rows, n in [:plan.rows.size] do
    let c ← checkedRow ((base ++ `row).num n) source lib body.fields.length prior row
    prior := prior.push c
  let some root := prior.back? | throwError "empty plan"
  -- Check that the plan starts at the actual function entry. An arbitrary
  -- well-typed suffix must not be publishable as a function certificate.
  let start := mkApp (mkConst ``entry) (mkApp (mkConst ``Source.body) source)
  let planType := mkApp4 (mkConst ``Proves) source lib start root.need
  let proof ← proveChecked (base ++ `plan) planType root.proof
  return ⟨{root with proof}, prior.map (·.need.constName!) ++ (← layoutFacts base body)⟩

end Svr.Verification
