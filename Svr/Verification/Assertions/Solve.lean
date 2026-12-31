import Svr.Verification.Assertions.Apply
import Svr.Verification.Assertions.Inline
import Svr.Verification.Assertions.Buffer

/-! Composition of Alaya entailments with the premises of physical steps.
All changes to a cell below are under the corresponding checked read or
write rule. No general theorem manufacturing one value from another is
available to the search. -/
namespace Svr.Verification.Assertions
open Lean Svr.Rust Svr.Semantics Svr.VC
open Alaya.BI (expose)

private def Answer.check (a : Answer) (rules : List Rule) : MetaM Expr := do
  for r in rules do
    unless a.used.contains r.id do
      throwError "explicit rule {r.id.owner}::{r.id.name} did not establish a reachable obligation"
  return a.proof

private def pairTarget (c : Context) (x y f : Expr) : MetaM Expr :=
  Meta.withLocalDeclD `left x fun a => Meta.withLocalDeclD `right y fun b => do
    let pair := mkApp4 (mkConst ``Prod.mk [0,0]) x y a b
    let inner := c.quantified ``Alaya.BI.existsOf y #[← Meta.mkLambdaFVars #[b] (mkApp f pair)]
    return c.quantified ``Alaya.BI.existsOf x #[← Meta.mkLambdaFVars #[a] inner]

private def selected (c : Context) (p : Expr) (r : Rule) :
    MetaM (Option (Expr × Expr)) := do
  let some h ← r.discharge | return none
  if ← Meta.isDefEq p r.input then return some (r.output,h)
  let some split ← c.select p r.input | return none
  let result := c.sep r.output split.frame
  let step := c.law ``Alaya.BI.mono
    #[r.input,r.output,split.frame,split.frame,h,c.refl split.frame]
  return some (result,c.trans p (c.sep r.input split.frame) result split.proof step)

private def missing (p q : Expr) : MetaM Answer := do
  if q.isAppOfArity ``missingTotal 3 then
    if let .lit (.strVal site) := q.appArg! then
      throwError "call at {site} only guarantees partial correctness"
  if q.isAppOfArity ``Resource.require 4 then
    throwError "unproved bound, invariant or decrease: {q.appFn!.appArg!}"
  if q.isAppOfArity ``Resource.read 5 || q.isAppOfArity ``Resource.write 5 then
    throwError "no matching cell for {q.getAppArgs[2]!} in the selected spatial resources"
  throwError "cannot establish the spatial conclusion\n  {p}\n⊢ {q}"

/-- Try to recover the witnesses of a spatial product from its actual
occurrences. Only the inferred terms escape this search. Introduction
and the proof of the full conclusion are replayed separately. -/
private partial def firstWitness (c : Context) (p q : Expr) : MetaM (Option Expr) := do
  let state ← saveState
  try
    let (zs,body) ← openAll q #[]
    if zs.isEmpty then return none
    let narrowed ← specialize? c body
    let target := (narrowed.map Prod.fst).getD body
    let some _ ← c.select p (c.footprint target) | return none
    inferEqualities zs[0]! target
    if narrowed.isSome then fillAbsent zs[0]! target
    let z ← instantiateMVars zs[0]!
    return if z.hasMVar then none else some z
  finally
    state.restore
where
  openAll (goal : Expr) (zs : Array Expr) : MetaM (Array Expr × Expr) := do
    let goal := expose goal
    unless goal.isAppOfArity ``Alaya.BI.existsOf 4 do return (zs,goal)
    let z ← Meta.mkFreshExprMVar goal.getAppArgs[1]!
    openAll (mkApp goal.appArg! z) (zs.push z)

private partial def derive (env : ScopeOfProof) (c : Context) (rules : List Rule)
    (before goal : Expr) : MetaM Answer := do
  let q := expose goal
  let step := derive env c rules
  if let some (out,proof) ← specialize? c q then
    let next ← step before out
    return {next with proof := c.trans before out q next.proof proof}
  -- Never identify an explicit application with automatic success.
  if q.isAppOfArity ``ite 5 then
    let a := q.getAppArgs
    let (test,yes,no) := (a[1]!,a[3]!,a[4]!)
    let left ← abstractOver `taken test (fun _ => step before yes)
    let right ← abstractOver `other (mkNot test) (fun _ => step before no)
    return ⟨c.law ``Resource.byCondition
      #[before,yes,no,test,a[2]!,left.proof,right.proof],left.used ++ right.used⟩
  let req := q.isAppOfArity ``Resource.require 4
  if req || (q.isAppOfArity ``Alaya.BI.sep 4 &&
      (expose q.appFn!.appArg!).isAppOfArity ``Alaya.BI.emptyFact 3) then
    let φ := if req then q.appFn!.appArg! else (expose q.appFn!.appArg!).appArg!
    if let some h ← proveFact φ then
      let next ← step before q.appArg!
      return {next with proof := c.law ``Resource.guardIntro #[before,q.appArg!,φ,h,next.proof]}
  for r in rules do
    if let some (out,h) ← selected c before r then
      let next ← derive env c (rules.filter (·.id != r.id)) out q
      return ⟨c.trans before out q h next.proof,r.id :: next.used⟩
  let p := expose before
  if !q.isAppOf ``localClaims then
    if let some proof ← c.align p q then return ⟨proof,[]⟩
  if q.isAppOfArity ``Alaya.BI.existsOf 4 then
    let ty := q.getAppArgs[1]!
    let f := q.appArg!
    if ← Meta.isDefEq ty (mkConst ``Unit) then
      let next ← step p (mkApp f (mkConst ``Unit.unit))
      return {next with proof := c.law ``Resource.unit #[p,f,next.proof]}
    if ty.isAppOfArity ``Prod 2 then
      let (x,y) := (ty.appFn!.appArg!,ty.appArg!)
      let next ← step p (← pairTarget c x y f)
      return {next with proof := c.law ``Resource.both #[p,x,y,f,next.proof]}
    if let some z ← firstWitness c p q then
      let next ← step p (mkApp f z)
      let use := c.quantified ``Alaya.BI.witness ty #[f,z]
      return {next with proof := c.trans p (mkApp f z) q next.proof use}
    if p.isAppOfArity ``Alaya.BI.existsOf 4 && (← Meta.isDefEq p.getAppArgs[1]! ty) then
      let next ← abstractOver `witness ty fun x => do
        let h ← step (mkApp p.appArg! x) (mkApp f x)
        let use := c.quantified ``Alaya.BI.witness ty #[f,x]
        return {h with proof := c.trans (mkApp p.appArg! x) (mkApp f x) q h.proof use}
      return {next with proof := c.quantified ``Alaya.BI.unpack ty #[p.appArg!,q,next.proof]}
  -- Try passing an intact predicate first. Unpacking it can lose the
  -- relation that determines the callee's mathematical arguments.
  if q.isAppOfArity ``Resource.invoke 6 || q.isAppOfArity ``Resource.pending 7 then
    let a := q.getAppArgs
    let (slot,views,args,k) := (a[2]!,a[3]!,a[4]!,a[5]!)
    let state ← saveState
    let ready ← try
      let inst ← inferInstanceFor env c p slot views args a[6]?
      let part := inst.part
      let pre ← derive env c [] part.selected inst.input
      let split := c.trans p (c.sep part.selected part.frame) (c.sep inst.input part.frame)
        part.proof (c.law ``Alaya.BI.mono
          #[part.selected,inst.input,part.frame,part.frame,pre.proof,c.refl part.frame])
      pure (some (inst,split))
    catch ex =>
      state.restore
      let canOpen := fun (x : Expr) => pure (x.isAppOfArity ``Alaya.BI.existsOf 4 ||
        x.isAppOfArity ``ite 5 || x.isAppOfArity ``Alaya.BI.emptyFact 3)
      unless (← c.focus canOpen p).isSome do throw ex
      pure none
    if let some (inst,split) := ready then
      let frame := inst.part.frame
      let next ← abstractOver `result (mkConst ``Values) fun r =>
        abstractOver `returned (expose (mkApp inst.observed r)) fun _ =>
          step (c.sep (mkApp inst.output r) frame) (mkApp k r)
      let law := if q.isAppOf ``Resource.invoke then ``Resource.calling else ``Resource.preparing
      let proof := c.law law #[p,frame,slot,views,args,k,inst.index,split,next.proof]
      return {next with proof}
  if p.isAppOfArity ``Alaya.BI.existsOf 4 then
    let ty := p.getAppArgs[1]!
    let next ← abstractOver `witness ty (fun x => step (mkApp p.appArg! x) q)
    return {next with proof := c.quantified ``Alaya.BI.unpack ty #[p.appArg!,q,next.proof]}
  if let some ⟨ex,r,split⟩ ← c.focus (fun x => pure (x.isAppOfArity ``Alaya.BI.existsOf 4)) p then
    let ty := ex.getAppArgs[1]!
    let f := ex.appArg!
    let next ← abstractOver `witness ty (fun x => step (c.sep (mkApp f x) r) q)
    return {next with proof := c.law ``Resource.unpackFrame #[p,q,r,ty,f,split,next.proof]}
  if let some ⟨cond,r,split⟩ ← c.focus (fun x => pure (x.isAppOfArity ``ite 5)) p then
    let a := cond.getAppArgs
    let (test,yes,no) := (a[1]!,a[3]!,a[4]!)
    let under (branch : Expr) := do
      let here := c.sep branch r
      if let some h ← arithmetic (mkConst ``False) then
        return Answer.mk (c.law ``Resource.absurd #[here,q,h]) []
      step here q
    let left ← abstractOver `present test (fun _ => under yes)
    let right ← abstractOver `absent (mkNot test) (fun _ => under no)
    return ⟨c.law ``Resource.casesFrame
      #[p,q,r,no,test,a[2]!,yes,split,left.proof,right.proof],left.used ++ right.used⟩
  if let some ⟨fact,r,split⟩ ← c.focus (fun x => pure (x.isAppOfArity ``Alaya.BI.emptyFact 3)) p then
    let φ := fact.appArg!
    let next ← abstractOver `learned φ (fun _ => step r q)
    let proof := c.law ``Alaya.BI.emptyElim #[φ,r,q,next.proof]
    return {next with proof := c.trans p (c.sep fact r) q split proof}
  if q.isAppOfArity ``localClaims 6 then
    let .body t := env | throwError "a local proof requires an actual program point"
    return ← inlineAt t c p q
      (fun rs a b => do (← derive env c rs a b).check rs)
      (fun after => step after q.appArg!)
  if q.isAppOfArity ``Resource.copyBuffer 8 then
    return ← bufferCopy c p q step
  if q.isAppOfArity ``Resource.allocateBuffer 6 || q.isAppOfArity ``Resource.releaseBuffer 7 then
    return ← bufferLifetime c p q step
  if q.isAppOfArity ``Resource.create 6 || q.isAppOfArity ``Resource.dispose 6 then
    let a := q.getAppArgs
    let (views,ty,v,k) := (a[2]!,a[3]!,a[4]!,a[5]!)
    let ticket := mkApp views (mkApp (mkConst ``CellPath.allocation) ty)
    let bytes := mkApp views (mkApp2 (mkConst ``CellPath.member) (mkNatLit 0) ty)
    if q.isAppOf ``Resource.create then
      let next ← abstractOver `fresh (mkConst ``Int) fun key =>
        abstractOver `bounds (valid key (.address false)) fun _ =>
          let block := c.sep (mkApp2 ticket key (mkIntLit 0)) (mkApp2 bytes key v)
          step (c.sep block p) (mkApp k key)
      return {next with proof := c.law ``Resource.creating #[p,views,ty,v,k,next.proof]}
    if let some ⟨_,r,split⟩ ← c.focus (Meta.isDefEq · (mkApp2 ticket v (mkIntLit 0))) p then
      let matchesCell := fun atom : Expr => do
        if !atom.isApp then return false
        Meta.isDefEq atom.appFn! (mkApp bytes v)
      if let some ⟨atom,s,used⟩ ← c.focus matchesCell r then
        let next ← step s k
        let proof := c.law ``Resource.disposing #[p,k,r,s,views,ty,v,atom.appArg!,split,used,next.proof]
        return {next with proof}
      throwError "deallocation requires all initialized bytes of the allocation at {v}"
    throwError "deallocation requires the allocation ticket at {v}"
  if q.isAppOfArity ``Resource.borrowBuffer 7 then
    let .body t := env | throwError "an element loan requires an actual program point"
    return ← borrowElement t c p q step
  if q.isAppOfArity ``Resource.rawRead 7 || q.isAppOfArity ``Resource.rawWrite 8 then
    let .body t := env | throwError "a raw access requires an actual program point"
    return ← rawAccess t c p q step
  if q.isAppOfArity ``Resource.read 5 || q.isAppOfArity ``Resource.write 5 then
    let (cell,arg,k) := (q.getAppArgs[2]!,q.getAppArgs[3]!,q.appArg!)
    -- A callee may return the same address under a new observation.
    -- Infer only the payload. Rewriting the address requires a proof
    -- before the load or store can consume the selected occurrence.
    let value ← Meta.mkFreshExprMVar (mkConst ``Int)
    if let some s ← c.select p (mkApp cell value) (some sameArguments) then
      let v ← instantiateMVars value
      if v.hasMVar then throwError "unresolved cell contents"
      let (atom,r,split) := (mkApp cell v,s.frame,← instantiateMVars s.proof)
      if q.isAppOf ``Resource.read then
        let .body t := env | throwError "a read requires an actual program point"
        let some ty := t.graph.rows.findSome? fun row =>
            match row.info.action with
            | .loadIndex _ src _ => if toExpr src.element == arg then some src.element else none
            | _ => none
          | throwError "unknown element type"
        let next ← abstractOver `loaded (valid v ty) (fun _ => step (c.sep atom r) (mkApp k v))
        return {next with proof := c.law ``Resource.reading #[p,r,cell,arg,k,v,split,next.proof]}
      let next ← step (c.sep (mkApp cell arg) r) k
      return {next with proof := c.law ``Resource.writing #[p,k,r,cell,v,arg,split,next.proof]}
  if let some (out,h) ← c.restore? p (some sameArguments) then
    let next ← step out q
    return {next with proof := c.trans p out q h next.proof}
  if let some proof ← c.align p q sameArguments proveFact then return ⟨proof,[]⟩
  if let some h ← arithmetic (mkConst ``False) then
    return ⟨c.law ``Resource.absurd #[p,q,h],[]⟩
  missing p q

def discharge (t : Task) (ctx : Context) (s : Scope) (index : Nat) (input : Option Application)
    (names : List Svr.Spec.Member) (fuel : Option Expr) (entry := false) : MetaM Expr := do
  let (args,p) ← match input with
    | some input => do
      let args ← ctx.arguments t.sig s input
      pure (args,← predicate t.lib ctx input args)
    | none => do pure (#[],← inputClaim ctx t.sig)
  let rules ← instantiate t ctx args names
  let p := if entry then ctx.restrict t.fields p else p
  let q ← flow t ctx fuel index s t.graph.rows.size
  let ans ← derive (.body t) ctx rules p q
  let proof ← ans.check rules
  Meta.check proof
  unless ← Meta.isDefEq (← Meta.inferType proof) (ctx.law ``Alaya.BI.entails #[p,q]) do
    throwError "invalid spatial proof of {q}"
  return proof

/-- Prove the same saved continuation as at a call site, now with a
universally quantified client parameters and no implementation body. -/
def refineSlot (actual promised : Slot) : MetaM (Expr × Expr) :=
  Meta.withLocalDeclD `index (mkApp (mkConst ``Resource.Procedure.Ghost) promised.term) fun g =>
  withContext [] fun c => do
    let inputs := promised.signature.inputs.zipIdx.map (fun (ty,i) => (ty,vals c.seed i))
    Meta.withLocalDeclD `accepted (bounds inputs) fun h => do
      let (p,k) ← instantiateSpec c promised.term g c.cells c.seed
      let index ← inferIndex c actual g p
      let q := c.law ``Resource.pending #[actual.term,c.cells,c.seed,k,mkApp index g]
      let answer ← derive (.contract actual) c [] p q
      return (index,← Meta.mkLambdaFVars #[g,c.carrier,c.bi,c.cells,c.seed,h] answer.proof)

end Svr.Verification.Assertions
