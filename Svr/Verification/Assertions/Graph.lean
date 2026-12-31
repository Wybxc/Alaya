import Svr.Verification.Generate
import Svr.VC.Cuts

/-! Reuse the checked instruction and graph planner. Cuts are identified
by the projected MIR site, including initialization and permission state.
All occurrences of an annotated point use the same predicate, even if a
temporary requires peeling an initial traversal. -/
namespace Svr.Verification.Assertions
open Lean Svr.VC Svr.Semantics Svr.Rust
open Svr.Spec (HeapEffect)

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
  effect : HeapEffect := .stable

structure Graph where
  capacity : Nat
  mode : Svr.Spec.Correctness
  effect : HeapEffect
  code : Source
  source : Expr
  body : Expr
  slots : List Slot
  lib : Expr
  rows : Array Row
  contract : Option Annotation
  headers : Array Nat
  markers : List (Nat × Expr)

private def edgeToCut (source : Expr) (site : Site) : Node :=
  let target := toExpr site
  ⟨target,mkApp2 (mkConst ``Resource.cut) source target,mkApp2 (mkConst ``Resource.Proves.cut) source target⟩

private def node (cap : Nat) (name : Name) (source : Expr) (size : Nat)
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
    #[toExpr cap,mode,lib,sig,toExpr size,toExpr row.info.action,args,toExpr row.info.marks.steps]
  let need ← defineChecked (name ++ `vc) condition
  let evidence := mkAppN (mkConst ``Resource.Proves.row)
    #[toExpr cap, source, site, info, args, ← okRefl info, proof, ← Meta.mkEqRefl (toExpr true)]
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

/-- Estimate a common budget at cuts. A cycle that repeatedly spends
space needs a separate bounded iteration argument. The row proofs and
every cut recheck this estimate independently. -/
private def estimate (cap : Nat) (slots : List Slot) (rows : Array Row) (cuts : Array Nat) :
    MetaM (HeapEffect × HeapEffect) := do
  let fees := slots.map Slot.effect
  let scan (restart : HeapEffect) := do
    let mut prior : Array HeapEffect := #[]
    let mut needed := HeapEffect.stable
    for row in rows, j in [:rows.size] do
      let mut tail := HeapEffect.empty
      for k in row.children.reverse do
        let some child := if cuts.contains k then some restart else prior[k]?
          | throwError "missing spatial successor {k}"
        tail := child.join tail
      unless Resource.compatible fees tail row.info.action do
        throwError "fresh allocation after a call at {row.site.control.pc} needs a bound on the callee's allocation history"
      let effect := Resource.charge cap fees tail row.info.action
      if cuts.contains j then needed := needed.join effect
      prior := prior.push effect
    let some root := prior.back? | throwError "empty spatial graph"
    pure (needed,root)
  let (restart,root) ← scan .stable
  if restart = .stable then return (restart,root)
  let (needed,root) ← scan restart
  unless restart.covers needed do throwError "unbounded heap growth around a loop"
  return (restart,root)

def graph (cap : Nat) (mode : Svr.Spec.Correctness) (base : Name) (imports : Imports) (u : Source) (slots : List Slot) : MetaM Graph := do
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
  unless loops.all headers.contains do
    throwError "a spatial loop needs an invariant"
  -- A peeled entry and the stable back edge share the same source-level
  -- measure. As on the field path, inference only proposes a candidate.
  let mut rows := rows
  for i in loops do
    let some row := rows[i]? | throwError "missing loop header"
    rows := rows.set! i {row with loop := Plan.propose mode u.body rows i}
  let (restart,fee) ← estimate cap slots rows headers
  let code ← defineChecked (base ++ `source) (toExpr u)
  let body := mkApp (mkConst ``Source.body) code
  let lib ← defineChecked (base ++ `imports)
    (← Meta.mkListLit (mkConst ``Resource.Procedure) (slots.map Slot.term))
  let source ← defineChecked (base ++ `client)
    (mkApp5 (mkConst ``Resource.OpenSource.mk) code lib (toExpr mode) (toExpr restart) (← Meta.mkEqRefl (toExpr u.body.imports)))
  return ⟨cap,mode,fee.external (objectCost u.body.cfg.objects),u,source,body,slots,lib,rows,entrySpec,headers,markers⟩

structure Reified where
  nodes : Array Node
  entry : Node

def Graph.reify (g : Graph) (base : Name) : MetaM Reified := do
  let mut prior := #[]
  for row in g.rows, n in [:g.rows.size] do
    let c ← node g.capacity ((base ++ `row).num n) g.source g.code.body.fields.length g.rows g.headers prior row
    prior := prior.push c
  let some root := prior.back? | throwError "empty plan"
  let actual := mkApp (mkConst ``VC.entry) g.body
  let checked ← proveChecked (base ++ `plan)
    (mkApp3 (mkConst ``Resource.Proves) g.source actual root.need) root.proof
  return ⟨prior,{root with proof := checked}⟩

end Svr.Verification.Assertions
