import Svr.Verification.Clients
import Svr.Verification.Link
import Svr.VC.Rank

/-! A recursive body uses the same instruction VCs as an ordinary
client, parameterized by its entry rank. Only the link step can
discharge all of the recursive imports at once. -/
namespace Svr.Verification.Recursion
open Lean Lean.Elab Alaya Svr.Protocol Svr.Spec Svr.Rust Svr.Semantics Svr.VC
open Svr.Link.Recursive

structure Client where
  input : Input.Item
  api : API
  members : List String
  slots : List API
  rank : Scalar
  body : Expr
  requests : Expr
  ranked : Expr
  bounded : Expr
  plan : Plan

private def boundProof (spec rank : Expr) (eqs : Array Name) : Term.TermElabM Expr := do
  let target := mkApp3 (mkConst ``Bounded) spec rank (toExpr rankCapacity)
  let defs := eqs.map mkIdent
  let term ← `(by
    intro s h
    simp [$[$defs:ident],*, PublicSpec.contract, PublicSpec.clauses, PublicSpec.withViews,
      Svr.Spec.Formula.holds, Scalar.eval, Op.apply, fits, bit, Svr.Logic.get_snapshot,
      read_list, data_list, List.range'_succ] at h ⊢
    <;> omega)
  solve term target

private def checkMember (basis : Language.Basis) (imports : Imports) (ns : Name)
    (prior : List (String × API)) (peers : List (String × API × Scalar))
    (f : Input.Item) : Term.TermElabM Client := do
  let base := checkedName ns f.label
  let some (_,api,rank) := peers.find? (·.1 == f.identity)
    | throwError "missing recursive signature"
  let mut slots := []
  let mut requirements := []
  let mut measures := []
  for target in f.imports do
    let .direct id := target | throwError "recursion requires direct calls"
    let (other,variant) ← match peers.find? (·.1 == id) with
      | some (_,a,v) => pure (a,some v)
      | none => do
        let some (_,a) := prior.find? (·.1 == id) | throwError "missing external provider"
        pure (a,none)
    slots := other :: slots
    measures := variant :: measures
    requirements := mkApp2 (mkConst ``Request.mk) other.spec (toExpr variant) :: requirements
  slots := slots.reverse
  measures := measures.reverse
  let requests ← Meta.mkListLit (mkConst ``Request) requirements.reverse
  let src : Source := ⟨⟨f.cfg,slots.map API.signature⟩,f.loans,f.proofs⟩
  let plan ← Lean.ofExcept (Plan.build src api.mode)
  let source ← defineChecked (base ++ `source) (toExpr src)
  let body := mkApp (mkConst ``Source.body) source
  let spec ← defineChecked (base ++ `spec) api.spec
  let r := toExpr rank
  let (ranked,eqs) ← Meta.withLocalDeclD `depth (mkConst ``Nat) fun k => do
    let above := mkApp3 (mkConst ``below) api.spec r (mkApp (mkConst ``Nat.succ) k)
    let restricted := (slots.zip measures).map fun (other,v) =>
      match v with
      | some variant => mkApp3 (mkConst ``below) other.spec (toExpr variant) k
      | none => other.spec
    let lib ← Meta.mkListLit (mkConst ``PublicSpec) restricted
    let g ← generate imports base source lib src.body plan api.mode
    let solution ← prove basis imports f.toProcedure above g none
    let proof := mkAppN (mkConst ``Svr.VC.checkBody)
      #[source,lib,above,g.root.need,← okRefl (toExpr ()),
        ← Meta.mkEqRefl (toExpr f.cfg.signature),← Meta.mkEqRefl (toExpr src.body.imports),
        ← okRefl (toExpr (Svr.Logic.roots src.body)),g.root.proof,solution.proof]
    return (← Meta.mkLambdaFVars #[k] proof,g.equations)
  let proof ← proveChecked (base ++ `ranked) (mkApp4 (mkConst ``Ranked) body requests spec r) ranked
  let bound ← try boundProof api.spec r eqs
    catch e =>
      throwError "could not prove the entry rank of {f.label} is below {rankCapacity} for the stack reservation\n{e.toMessageData}"
  let bounded ← proveChecked (base ++ `bounded)
    (mkApp3 (mkConst ``Bounded) spec r (toExpr rankCapacity)) bound
  Language.audit [proof.constName!,bounded.constName!]
  return ⟨f,api,peers.map Prod.fst,slots,rank,body,requests,proof,bounded,plan⟩

private def candidates (prior : List (String × API)) (items : List Input.Item) :
    Term.TermElabM (List (List Scalar)) := do
  -- A written measure is a proof obligation, even if another measure
  -- would suffice for the stack bound or the function only promises WP.
  if let some declared := items.mapM (·.decreases) then return [declared]
  let group ← items.mapM fun f => do
    let slots ← f.imports.mapM fun target => do
      let .direct id := target | throwError "recursion requires direct calls"
      if let some i := items.findIdx? (·.identity == id) then
        if let some g := items[i]? then return (g.cfg.signature,some i)
      let some (_,a) := prior.find? (·.1 == id) | throwError "missing external provider"
      return (a.signature,none)
    let src : Source := ⟨⟨f.cfg,slots.map Prod.fst⟩,f.loans,f.proofs⟩
    return Rank.Member.mk src (slots.map Prod.snd)
  let proposals := Rank.propose group
  if items.all (·.decreases.isNone) then return proposals
  return (proposals.map fun ranks =>
    items.zipWith (fun f rank => f.decreases.getD rank) ranks).eraseDups

/-- Start with the strongest contract for every member. Weakening a
default request can invalidate other members' proofs, so discard the
entire attempt and recheck every import against the new contracts.
Each retry weakens a distinct member. A requested TWP is never weakened. -/
def certify (basis : Language.Basis) (imports : Imports) (bindings : Clause.Bindings)
    (ns : Name) (prior : List (String × API)) (items : List Input.Item) :
    Term.TermElabM (List Client) := do
  for f in items do
    unless f.operations.isEmpty && f.proofs.all (·.predicate.isNone) do
      throwError "recursion currently requires first-order field contracts"
    if let .error err := Svr.Link.checkSlots f.toProcedure f.imports.length then throwError "{err}"
  let ranks ← candidates prior items
  let mut failure := ""
  for proposal in ranks do
    let mut weakened : List String := []
    for _ in [:items.length+1] do
      let saved ← Term.saveState
      let peers ← (items.zip proposal).mapM fun (f,rank) => do
        let mode := if weakened.contains f.identity then Correctness.partial else .total
        let spec ← specification bindings f.cfg.signature f.requires f.ensures mode
        let api ← publicAPI mode f.toProcedure f.ensures spec
        return (f.identity,api,rank)
      let mut clients := []
      let mut failed := none
      for f in items do
        try
          let client ← checkMember basis imports ns prior peers f
          clients := client :: clients
        catch e =>
          failure ← e.toMessageData.toString
          failed := some f
          break
      let some f := failed | return clients.reverse
      saved.restore
      if f.requested == .total || weakened.contains f.identity then break
      weakened := f.identity :: weakened
  throwError "recursive calls need a bounded decreasing rank and a safe body for every member\n{failure}"


private structure Entry where
  base : Name
  client : Client
  image : Expr
  member : Expr
  index : Nat

private def Entry.mem (x : Entry) (group : Expr) : MetaM Expr := do
  let someX ← Meta.mkSome (mkConst ``Svr.Link.Recursive.Member) x.member
  return mkApp4 (mkConst ``contains) group (toExpr x.index) x.member (← Meta.mkEqRefl someX)

private def proveCapacity (term : Expr) : MetaM Expr := do
  let .forallE _ cond .. ← Meta.inferType term | throwError "missing stack condition"
  return mkApp term (← Meta.mkDecideProof cond)

/-- Recompute each slot from the concrete, shared program. External
implementations have already been checked. The only other evidence
available in this phase is membership in this very component. -/
def bind (ns : Name) (program : Expr) (clients : List (Client × Expr))
    (prior : List (String × Provider)) : MetaM (List (String × Provider)) := do
  let entries ← clients.zipIdx.mapM fun ((c,code),idx) => do
    let base := checkedName ns c.input.label
    let image ← defineChecked (base ++ `image) (mkApp2 (mkConst ``Image.mk) program code)
    let member := mkApp3 (mkConst ``Svr.Link.Recursive.Member.mk) image c.api.spec (toExpr c.rank)
    return Entry.mk base c image member idx
  let some first := entries.head? | throwError "empty recursive component"
  let group ← Meta.mkListLit (mkConst ``Svr.Link.Recursive.Member) (entries.map Entry.member)
  let cap := toExpr rankCapacity
  let frame := toExpr (entries.foldl (fun size e =>
    max size (objectCost e.client.input.cfg.objects)) 0)
  let deps := entries.flatMap fun e => e.client.input.imports.filterMap fun
    | .direct id => some id
    | _ => none
  let others := prior.filterMap fun (id,p) => if deps.contains id then some p.image else none
  let outside := mkApp (mkConst ``importsCost) (← Meta.mkListLit (mkConst ``Image) others)
  let relation := mkApp2 (mkConst ``Slot) group outside
  let mut steps := mkApp4 (mkConst ``Svr.Link.Recursive.Steps.nil) group outside frame cap
  for e in entries.reverse do
    let c := e.client
    let mut providers := []
    for callee in c.input.imports do
      let .direct id := callee | throwError "expected a direct target"
      let slot ← if let some x := entries.find? (·.client.input.identity == id) then do
          let v := mkApp2 (mkConst ``Request.mk) x.client.api.spec (toExpr (some x.client.rank))
          let p := mkApp4 (mkConst ``Slot.internal) group outside x.member (← x.mem group)
          pure (Target.mk x.image v p)
        else do
          let some (_,p) := prior.find? (·.1 == id) | throwError "missing provider in recursive group"
          let v := mkApp2 (mkConst ``Request.mk) p.api.spec (toExpr (none : Option Scalar))
          let link := mkApp5 (mkConst ``Slot.external) group outside p.image p.api.spec p.provides
          pure (Target.mk p.image v (← proveCapacity link))
      providers := slot :: providers
    let (images,linked) ← linkedSlots (mkConst ``Request) relation c.requests providers.reverse
    let resolved ← Meta.mkEqRefl (← Meta.mkSome (← Meta.inferType images) images)
    let mut term := mkAppN (mkConst ``Svr.Link.Recursive.step)
      #[group,outside,frame,cap,e.member,c.requests,images,c.ranked,resolved,linked,c.bounded]
    -- local frame, overall budget and representable initial heap
    for _ in [:3] do term ← proveCapacity term
    let here ← proveChecked (e.base ++ `binding)
      (mkApp5 (mkConst ``Svr.Link.Recursive.Step) group outside frame cap e.member) term
    steps ← Meta.mkAppM ``Svr.Link.Recursive.Steps.cons #[here,steps]
  let all ← proveChecked (first.base ++ `component)
    (mkApp5 (mkConst ``Svr.Link.Recursive.Steps) group outside frame cap group) steps
  entries.mapM fun e => do
    let proof ← Meta.mkAppM ``provide #[all,← e.mem group]
    let result ← proveChecked (e.base ++ `provides)
      (mkApp2 (mkConst ``Svr.Logic.Provides) e.image (mkConst (e.base ++ `spec))) proof
    Language.audit [result.constName!]
    return (e.client.input.identity, Provider.mk e.client.api e.image result)

end Svr.Verification.Recursion
