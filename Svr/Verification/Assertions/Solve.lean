import Svr.Verification.Assertions.Apply

/-! Composition of Alaya entailments with the premises of physical steps.
All changes to a cell below are under the corresponding checked read or
write rule. No general theorem manufacturing one value from another is
available to the search. -/
namespace Svr.Verification.Assertions
open Lean Svr.Rust Svr.Semantics Svr.VC
open Alaya.BI (expose)

structure Answer where
  proof : Expr
  used : List Svr.Spec.Member := []
  deriving Inhabited

private def Answer.check (a : Answer) (rules : List Rule) : MetaM Expr := do
  for r in rules do
    unless a.used.contains r.id do
      throwError "explicit rule {r.id.owner}::{r.id.name} did not establish a reachable obligation"
  return a.proof

private def abstractOver (name : Name) (ty : Expr) (k : Expr → MetaM Answer) : MetaM Answer :=
  Meta.withLocalDeclD name ty fun x => do
    let ans ← k x
    return {ans with proof := ← Meta.mkLambdaFVars #[x] ans.proof}

private def pairTarget (c : Context) (x y f : Expr) : MetaM Expr :=
  Meta.withLocalDeclD `left x fun a => Meta.withLocalDeclD `right y fun b => do
    let pair := mkApp4 (mkConst ``Prod.mk [0,0]) x y a b
    let inner := c.quantified ``Alaya.BI.existsOf y #[← Meta.mkLambdaFVars #[b] (mkApp f pair)]
    return c.quantified ``Alaya.BI.existsOf x #[← Meta.mkLambdaFVars #[a] inner]

private def ruleArgs (app : Application) (claim : Expr) : Array Expr :=
  let args := claim.getAppArgs
  args.extract (args.size - app.args.length) args.size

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
  if q.isAppOfArity ``Resource.require 4 then
    throwError "unproved bound, invariant or decrease: {q.appFn!.appArg!}"
  if q.isAppOfArity ``Resource.read 5 || q.isAppOfArity ``Resource.write 5 then
    throwError "no matching cell for {q.getAppArgs[2]!} in the selected spatial resources"
  throwError "cannot establish the spatial conclusion\n  {p}\n⊢ {q}"

private partial def derive (env : ScopeOfProof) (c : Context) (rules : List Rule)
    (before goal : Expr) : MetaM Answer := do
  let q := expose goal
  let step := derive env c rules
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
    if let some h ← arithmetic φ then
      let next ← step before q.appArg!
      return {next with proof := c.law ``Resource.guardIntro #[before,q.appArg!,φ,h,next.proof]}
  for r in rules do
    if let some (out,h) ← selected c before r then
      let next ← derive env c (rules.filter (·.id != r.id)) out q
      return ⟨c.trans before out q h next.proof,r.id :: next.used⟩
  if q.isAppOfArity ``checkpoint 4 then
    let .body t := env | throwError "a checkpoint requires an actual program point"
    let args := q.getAppArgs
    let some i := args[1]!.nat? | throwError "invalid checkpoint"
    let some a := t.graph.rows[i]?.bind (·.info.marks.predicate) | throwError "missing checkpoint"
    let .checkpoint f := a.claim | throwError "wrong kind of checkpoint"
    let (claim,tail) := (args[2]!,args[3]!)
    let uses ← instantiate t c (ruleArgs f claim) a.rules
    let input := (uses.head?.map (·.input)).getD claim
    if !(← Meta.isDefEq before input) then
      if let some part ← c.select before input then
        let h ← (← derive env c uses input claim).check uses
        let next ← step (c.sep claim part.frame) tail
        let proof := c.law ``throughFrame
          #[args[1]!,before,input,claim,part.frame,tail,part.proof,h,next.proof]
        return {next with proof}
    let h ← (← derive env c uses before claim).check uses
    let next ← step claim tail
    return {next with proof := c.law ``through #[args[1]!,before,claim,tail,h,next.proof]}
  let p := expose before
  if let some proof ← c.align p q then return ⟨proof,[]⟩
  if q.isAppOfArity ``Alaya.BI.existsOf 4 then
    let ty := q.getAppArgs[1]!
    let f := q.appArg!
    if ty.isConstOf ``Unit then
      let next ← step p (mkApp f (mkConst ``Unit.unit))
      return {next with proof := c.law ``Resource.unit #[p,f,next.proof]}
    if ty.isAppOfArity ``Prod 2 then
      let (x,y) := (ty.appFn!.appArg!,ty.appArg!)
      let next ← step p (← pairTarget c x y f)
      return {next with proof := c.law ``Resource.both #[p,x,y,f,next.proof]}
    if p.isAppOfArity ``Alaya.BI.existsOf 4 && (← Meta.isDefEq p.getAppArgs[1]! ty) then
      let next ← abstractOver `witness ty fun x => do
        let h ← step (mkApp p.appArg! x) (mkApp f x)
        let use := c.quantified ``Alaya.BI.witness ty #[f,x]
        return {h with proof := c.trans (mkApp p.appArg! x) (mkApp f x) q h.proof use}
      return {next with proof := c.quantified ``Alaya.BI.unpack ty #[p.appArg!,q,next.proof]}
  if p.isAppOfArity ``Alaya.BI.existsOf 4 then
    let ty := p.getAppArgs[1]!
    let next ← abstractOver `witness ty (fun x => step (mkApp p.appArg! x) q)
    return {next with proof := c.quantified ``Alaya.BI.unpack ty #[p.appArg!,q,next.proof]}
  if let some ⟨fact,r,split⟩ ← c.focus (fun x => pure (x.isAppOfArity ``Alaya.BI.emptyFact 3)) p then
    let φ := fact.appArg!
    let next ← abstractOver `learned φ (fun _ => step r q)
    let proof := c.law ``Alaya.BI.emptyElim #[φ,r,q,next.proof]
    return {next with proof := c.trans p (c.sep fact r) q split proof}
  if q.isAppOfArity ``Resource.invoke 6 || q.isAppOfArity ``Resource.pending 7 then
    let a := q.getAppArgs
    let (slot,views,args,k) := (a[2]!,a[3]!,a[4]!,a[5]!)
    let inst ← inferInstanceFor env c p slot views args a[6]?
    let part := inst.part
    let pre ← derive env c [] part.selected inst.input
    let split := c.trans p (c.sep part.selected part.frame) (c.sep inst.input part.frame)
      part.proof (c.law ``Alaya.BI.mono
        #[part.selected,inst.input,part.frame,part.frame,pre.proof,c.refl part.frame])
    let next ← abstractOver `result (mkConst ``Values) fun r =>
      abstractOver `returned (expose (mkApp inst.observed r)) fun _ =>
        step (c.sep (mkApp inst.output r) part.frame) (mkApp k r)
    let law := if q.isAppOf ``Resource.invoke then ``Resource.calling else ``Resource.preparing
    let proof := c.law law #[p,part.frame,slot,views,args,k,inst.index,split,next.proof]
    return {next with proof}
  if q.isAppOfArity ``Resource.read 5 || q.isAppOfArity ``Resource.write 5 then
    let (cell,arg,k) := (q.getAppArgs[2]!,q.getAppArgs[3]!,q.appArg!)
    let matchesCell := fun a : Expr => do
      if !a.isApp then return false
      Meta.isDefEq a.appFn! cell
    if let some ⟨atom,r,split⟩ ← c.focus matchesCell p then
      let v := atom.appArg!
      if q.isAppOf ``Resource.read then
        let .body t := env | throwError "a read requires an actual program point"
        let some ty := t.sig.slices.find? (toExpr · == arg) | throwError "unknown element type"
        let next ← abstractOver `loaded (valid v ty) (fun _ => step (c.sep atom r) (mkApp k v))
        return {next with proof := c.law ``Resource.reading #[p,r,cell,arg,k,v,split,next.proof]}
      let next ← step (c.sep (mkApp cell arg) r) k
      return {next with proof := c.law ``Resource.writing #[p,k,r,cell,v,arg,split,next.proof]}
  if let some (out,h) ← c.restore? p then
    let next ← step out q
    return {next with proof := c.trans p out q h next.proof}
  if let some proof ← c.align p q sameArguments then return ⟨proof,[]⟩
  if let some h ← arithmetic (mkConst ``False) then
    return ⟨c.law ``Resource.absurd #[p,q,h],[]⟩
  missing p q

def discharge (t : Task) (ctx : Context) (s : Scope) (index : Nat) (input : Application)
    (names : List Svr.Spec.Member) (fuel : Option Expr) : MetaM Expr := do
  let args ← ctx.arguments t.sig s input
  let rules ← instantiate t ctx args names
  let p ← predicate t.lib ctx input args
  let q ← flow t ctx fuel index s t.graph.rows.size
  let ans ← derive (.body t) ctx rules p q
  let proof ← ans.check rules
  Meta.check proof
  unless ← Meta.isDefEq (← Meta.inferType proof) (ctx.law ``Alaya.BI.entails #[p,q]) do
    throwError "invalid spatial proof of {q}"
  return proof

/-- Prove the same saved continuation as at a call site, now with a
specified mathematical index and no implementation body in scope. -/
def refineSlot (actual promised : Slot) : MetaM Expr :=
  Meta.withLocalDeclD `index (mkApp (mkConst ``Resource.Procedure.Ghost) promised.term) fun g =>
  withContext [] fun c => do
    let inputs := promised.signature.inputs.zipIdx.map (fun (ty,i) => (ty,vals c.seed i))
    Meta.withLocalDeclD `accepted (bounds inputs) fun h => do
      let (p,k) ← instantiateSpec c promised.term g c.cells c.seed
      let q := c.law ``Resource.pending #[actual.term,c.cells,c.seed,k,g]
      let answer ← derive (.contract actual) c [] p q
      Meta.mkLambdaFVars #[g,c.carrier,c.bi,c.cells,c.seed,h] answer.proof

end Svr.Verification.Assertions
