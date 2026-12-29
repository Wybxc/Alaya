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

private def checkedRow (base : Name) (source lib : Expr) (prior : Array Certificate) (row : Row) :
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
      child.site, toExpr child.rank, toExpr rank, child.need, ← Meta.mkListLit (mkConst ``Demand) ds,
      ← okRefl child.site, child.proof, proof]
    rank := max rank child.rank
    es := edge :: es
    ds := child.need :: ds
  let demands ← Meta.mkListLit (mkConst ``Demand) ds
  let pc := toExpr row.site.control.pc
  let need ← defineChecked (base ++ `wp) (mkApp4 (mkConst ``demand) lib pc info demands)
  let witness := mkAppN (mkConst ``ValidPlan.row)
    #[source, lib, site, info, toExpr rank, demands, ← okRefl info, proof]
  let type := mkApp5 (mkConst ``ValidPlan) source lib site (toExpr row.rank) need
  let checked ← proveChecked (base ++ `valid) type witness
  return ⟨site, row.rank, need, checked⟩

/-- Row declarations are shared by all predecessors. No dependency points
at an implementation. The only external parameter is the public interface. -/
def generate (base : Name) (source lib : Expr) (plan : Plan) : MetaM Generated := do
  let mut prior := #[]
  for row in plan.rows, n in [:plan.rows.size] do
    let c ← checkedRow ((base ++ `row).num n) source lib prior row
    prior := prior.push c
  let some root := prior.back? | throwError "empty plan"
  -- Check that the plan starts at the actual function entry. An arbitrary
  -- well-typed suffix must not be publishable as a function certificate.
  let start := mkApp (mkConst ``entry) (mkApp (mkConst ``Source.body) source)
  let planType := mkApp5 (mkConst ``ValidPlan) source lib start (toExpr root.rank) root.need
  let proof ← proveChecked (base ++ `plan) planType root.proof
  return ⟨{root with proof}, prior.map (·.need.constName!)⟩

end Svr.Verification
