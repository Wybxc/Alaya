import Svr.Verification.Generate
import Svr.VC.Cuts

/-! Reuse the checked instruction and graph planner. Cuts are identified
by the projected MIR site, including initialization and permission state.
All occurrences of an annotated point use the same predicate, even if a
temporary requires peeling an initial traversal. -/
namespace Svr.Verification.Assertions
open Lean Svr.VC Svr.Semantics Svr.Rust

abbrev Annotation := Svr.Spec.PredicateSite Nat Scalar

structure Node where
  site : Expr
  need : Expr
  proof : Expr

structure Slot where
  mode : Svr.Spec.Correctness
  signature : Svr.Rust.Signature
  term : Expr
  description : Json

structure Graph where
  mode : Svr.Spec.Correctness
  code : Source
  source : Expr
  body : Expr
  slots : List Slot
  lib : Expr
  rows : Array Row
  contract : Annotation
  headers : Array Nat
  markers : List (Nat × Expr)

private def edgeToCut (source : Expr) (site : Site) : Node :=
  let target := toExpr site
  ⟨target,mkApp (mkConst ``Resource.cut) target,mkApp2 (mkConst ``Resource.Proves.cut) source target⟩

private def node (name : Name) (source : Expr) (size : Nat)
    (rows : Array Row) (cuts : Array Nat) (prior : Array Node) (row : Row) :
    MetaM Node := do
  let site := toExpr row.site
  let info := toExpr row.info
  let frame := toExpr row.info.after
  let children := edges row.info.action
  unless children.length == row.children.length do throwError "invalid successor count"
  let mut es : List Edge := []
  let mut ds : List Expr := []
  let mut proof := mkApp2 (mkConst ``Resource.Successors.nil) source frame
  for (edge, index) in (children.zip row.children).reverse do
    let some target := rows[index]? | throwError "missing successor {index}"
    let child ← if cuts.contains index then
        pure (edgeToCut source target.site)
      else
        let some c := prior[index]? | throwError "missing induction hypothesis {index}"
        pure {c with proof := ← Meta.mkAppM ``Resource.Proves.next #[c.proof]}
    proof := mkAppN (mkConst ``Resource.Successors.cons) #[source,frame,toExpr edge,toExpr es,
      child.site,child.need,← Meta.mkListLit (mkConst ``Resource.Demand) ds,
      ← okRefl child.site,child.proof,proof]
    es := edge :: es
    ds := child.need :: ds
  let args ← Meta.mkListLit (mkConst ``Resource.Demand) ds
  let body := mkApp (mkConst ``Source.body) (mkApp (mkConst ``Resource.OpenSource.toSource) source)
  let sig := mkApp (mkConst ``CFG.signature) (mkApp (mkConst ``Body.cfg) body)
  let lib := mkApp (mkConst ``Resource.OpenSource.slots) source
  let mode := mkApp (mkConst ``Resource.OpenSource.mode) source
  let condition := mkAppN (mkConst ``Resource.condition)
    #[mode,lib,sig,toExpr size,toExpr row.info.action,args,toExpr row.info.marks.steps]
  let need ← defineChecked (name ++ `vc) condition
  let evidence := mkApp6 (mkConst ``Resource.Proves.row) source site info args (← okRefl info) proof
  let checked ← proveChecked (name ++ `valid) (mkApp3 (mkConst ``Resource.Proves) source site need) evidence
  return ⟨site,need,checked⟩

private def atEntry (cfg : CFG) (pc : Point) : Bool :=
  pc.block == 0 && cfg.blocks.head?.any fun b => (b.statements.take pc.statement).all fun
    | .nop | .live _ | .dead _ => true
    | _ => false

/-- A pure proof in a spatial derivation uses the same Alaya theorem
and exact observations as a proof in a field derivation. Resource.fieldAt
replays field cuts against the private frame at that instruction. -/
private def localMarker (base : Name) (imports : Imports) (index : Nat)
    (script : Svr.Spec.ProofSite) (marks : Marks) : MetaM Expr := do
  let pc := script.point
  unless script.call.isNone && marks.header.isNone && marks.rank.isNone &&
      !marks.steps.isEmpty do throwError "expected a predicate checkpoint or local proof at {pc}"
  for step in marks.steps do
    match step with
    | .proved .. | .checkpoint .. | .spatial _ | .via .. => pure ()
    | .math .auto _ | .math (.exact _) (some _) => pure ()
    | .math .hole _ => throwError "proof! at {pc} has an open VC"
    | .math .. => throwError "give the mathematical proof at {pc} an explicit assertion"
  let evidence ← markerEvidence imports pc marks.steps
  proveChecked ((base ++ `marker).num index) (mkApp (mkConst ``VC.Derivable) (toExpr marks.steps)) evidence

def graph (mode : Svr.Spec.Correctness) (base : Name) (imports : Imports) (u : Source) (slots : List Slot) : MetaM Graph := do
  let (rows,loops) ← match Plan.graph u with
    | .ok r => pure r
    | .error e => throwError "{e}"
  let mut entrySpec := none
  let mut headers := #[]
  let mut markers := []
  for row in rows, index in [:rows.size] do
    let pc := row.site.control.pc
    let some a := row.info.marks.predicate
      | do
        if let some script := u.proofs.find? (·.point == pc) then
          markers := (index,← localMarker base imports index script row.info.marks) :: markers
        continue
    match a.claim with
    | .contract .. =>
      unless entrySpec.isNone && atEntry u.body.cfg pc do
        throwError "a unique predicate contract must precede executable statements"
      entrySpec := some a
    | .invariant _ _ _ =>
      unless loops.any (fun i => rows[i]?.any (·.site.control.pc == pc)) do
        throwError "invariant at {pc} does not mark a loop header"
      if !row.info.marks.steps.isEmpty then
        let steps := row.info.marks.steps
        let evidence ← markerEvidence imports pc steps
        let checked ← proveChecked ((base ++ `marker).num index)
          (mkApp (mkConst ``VC.Derivable) (toExpr steps)) evidence
        markers := (index,checked) :: markers
      headers := headers.push index
  let some contract := entrySpec | throwError "missing predicate contract"
  unless loops.all headers.contains do
    throwError "a spatial loop needs an invariant"
  -- A peeled entry and the stable back edge share the same source-level
  -- measure. As on the field path, inference only proposes a candidate.
  let mut rows := rows
  for i in loops do
    let some row := rows[i]? | throwError "missing loop header"
    rows := rows.set! i {row with loop := Plan.propose mode u.body rows i}
  let code ← defineChecked (base ++ `source) (toExpr u)
  let body := mkApp (mkConst ``Source.body) code
  let lib ← defineChecked (base ++ `imports)
    (← Meta.mkListLit (mkConst ``Resource.Procedure) (slots.map Slot.term))
  let source ← defineChecked (base ++ `client)
    (mkApp4 (mkConst ``Resource.OpenSource.mk) code lib (toExpr mode) (← Meta.mkEqRefl (toExpr u.body.imports)))
  return ⟨mode,u,source,body,slots,lib,rows,contract,headers,markers⟩

structure Reified where
  nodes : Array Node
  entry : Node

def Graph.reify (g : Graph) (base : Name) : MetaM Reified := do
  let mut prior := #[]
  for row in g.rows, n in [:g.rows.size] do
    let c ← node ((base ++ `row).num n) g.source g.code.body.fields.length g.rows g.headers prior row
    prior := prior.push c
  let some root := prior.back? | throwError "empty plan"
  let actual := mkApp (mkConst ``VC.entry) g.body
  let checked ← proveChecked (base ++ `plan)
    (mkApp3 (mkConst ``Resource.Proves) g.source actual root.need) root.proof
  return ⟨prior,{root with proof := checked}⟩

end Svr.Verification.Assertions
