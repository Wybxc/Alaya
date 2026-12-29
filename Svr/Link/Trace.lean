import Alaya.Language.Checking.Module

/-! Derive a universally quantified continuation for an actual sequence
of runtime calls. An existential witness returned by a logical proof is
insufficient for this use. Every result becomes a universally bound input
and only its callee's postcondition can be assumed. -/
namespace Svr.Link.Trace
open Alaya.Language Alaya Alaya.Proof Lean

deriving instance DecidableEq for Invocation

def runtime (contracts : List Law) (c : Invocation) : Bool := contracts.any (·.id == c.id)

/-- Project the externally observable calls and returned operand. Local
proof bodies are scoped. Only their continuations run on the outer trace.
The planner checks each body and separately checks that every non-runtime
invocation at this level is pure and binds no value. -/
def operands (contracts : List Law) : Code → Except String (List Invocation × Raw)
  | .conclude .. | .contract .. =>
    throw "trace: a proof of existence has no runtime return operand"
  | .ret _ (some value) _ => .ok ([], value)
  | .establish _ _ _ _ rest | .restrict _ _ rest |
      .localLaw _ _ _ rest | .subproof _ _ _ rest => operands contracts rest
  | .invoke _ _ c _ rest => do
    let (calls, last) ← operands contracts rest
    return (if runtime contracts c then c :: calls else calls, last)
  | _ => throw "trace: expected pure steps ending with the actual returned value"

def matchTrace (contracts : List Law) (code : Code) (calls : List Invocation) (last : Raw) :
    Except String Unit :=
  match operands contracts code with
  | .error e => .error e
  | .ok (actual, value) =>
    if actual = calls then
      if value = last then .ok () else .error "trace: proof returns a different value"
    else .error "trace: arguments or callee differ from runtime"

theorem matches_iff (contracts : List Law) (code : Code) (calls : List Invocation) (last : Raw) :
    matchTrace contracts code calls last = .ok () ↔ operands contracts code = .ok (calls, last) := by
  cases read : operands contracts code with
  | error => simp [matchTrace, read]
  | ok pair =>
    obtain ⟨actual, value⟩ := pair
    by_cases same : actual = calls <;> by_cases ret : value = last <;>
      simp [matchTrace, read, same, ret]

theorem logical_only (contracts : List Law) (calls : List Invocation) (last : Raw) (s : Site)
    (hint : Hint) :
    matchTrace contracts (.conclude s hint) calls last =
      .error "trace: a proof of existence has no runtime return operand" ∧
    matchTrace contracts (.contract s hint) calls last =
      .error "trace: a proof of existence has no runtime return operand" :=
  ⟨rfl,rfl⟩

/-- The enclosing trace never gains a call or a result from a local
proof, even if the body packages up a logical witness. -/
theorem local_trace (contracts : List Law) (s : Site) (d : Law) (body rest : Code) :
    operands contracts (.subproof s d body rest) = operands contracts rest ∧
    operands contracts (.localLaw s d body rest) = operands contracts rest := ⟨rfl, rfl⟩

/-- Generate the continuation independently of the proof. The postcondition of
each call is available immediately after its result, before the next call. -/
def continuation (contracts : List Law) (last : Raw) : List Invocation → Raw → Except String Raw
  | [], post => pure (openBinder last 0 0 post)
  | inv :: later, post => do
    let [d] := contracts.filter (·.id == inv.id) | throw s!"trace: missing contract {inv.id}"
    unless d.requires.isEmpty && d.params == 0 && inv.types.isEmpty &&
        d.args.length == inv.arguments.length do
      throw "trace: expected monomorphic total contract"
    let some ty := d.result | throw "trace: expected a value"
    let given ← fill inv.arguments.reverse 1 d.ensures
    let next ← continuation contracts last later (shift 1 1 post)
    return all ty (binary "Imp" given next)

/-- Check the local call against the actual active rule. Its result
must be a fact. Otherwise the next variable index would refer to a
logical witness in place of the latest runtime result. -/
def pureCall (f : Focus) (site : Site) (name : String) (inv : Invocation) (hint : Hint)
    (k : Focus → Build StepId) : Build StepId := do
  let c ← f.resolve inv
  if c.witness then throw "trace: unexpected fresh witness"
  let (prop, proof) ← f.discharge site hint c
  f.grant name prop proof k

/-- A projection or other cut before a later call keeps its original
context, including the absence of the later result and guarantee. -/
def follow (contracts : List Law) : Nat → Continue
  | 0 => fun _ _ => throw "trace: nesting limit exceeded"
  | n+1 => fun f code => do
    let k := follow contracts n
    let next := fun (g : Focus) (rest : Code) => k (g.afterEvidence.atPath "next") rest
    match code with
    | .establish s name p hint later =>
      let prop ← f.read p
      let proof ← f.need s "assert" prop hint
      f.grant name prop proof fun g => next g later
    | .invoke s name inv hint later =>
      f.checkImport inv hint
      if runtime contracts inv then
        f.variables (fun g =>
          (g.slotsFor 1).assumptions (fun t => next t later) [name]) 1
      else pureCall f s name inv hint (fun g => next g later)
    | .restrict _ ids body =>
      f.checkPolicy ids
      k (f.restrict {usingOnly := some ids}) body
    | .localLaw _ d body rest => f.bindLocalWith d body rest (Focus.planCode n) k false
    | .subproof _ d body rest => f.bindLocalWith d body rest (Focus.planCode n) k true
    | .ret site (some _) hint => f.finish site none hint
    | _ => throw "trace: expected pure steps ending with the actual returned value"

/-- Only the trace changes how the proof is assembled. Premise selection,
cut, lexical extension and the final pure sequence use the proof planner. -/
def generalize (i : Input) (contracts : List Law) (p : Program) (calls : List Invocation) (last : Raw) :
    Except String Plan := do
  matchTrace contracts p.code calls last
  unless i.closed do throw "trace: expected a closed client"
  if p.law.result.isNone || p.law.decreases.isSome then throw "trace: need a returning client"
  let goal ← continuation contracts last calls p.law.ensures
  let d := {p.law with result := none, ensures := goal}
  i.check d
  let f : Focus := {
    input := i, path := d.id, params := d.params, current := d.id, goal := d.statement }
  let (conclusion, draft) ← (f.lawBody d p.code (follow contracts 2048)).run {}
  let claim : Claim := {
    name := d.id, definitions := i.definitions, params := d.params,
    target := d.statement, allowed := draft.references.reverse }
  return .assemble claim draft.jobs ⟨draft.scopes, draft.steps, conclusion⟩

/-- Successful planning entails exact syntactic identity of the
projected calls and return operand, independently of any proof search. -/
theorem matched {i : Input} {contracts : List Law} {p : Program} {calls : List Invocation}
    {last : Raw} {out : Plan} (ok : generalize i contracts p calls last = .ok out) :
    operands contracts p.code = .ok (calls, last) := by
  apply (matches_iff ..).mp
  cases a : matchTrace contracts p.code calls last with
  | error =>
    unfold generalize at ok
    rw [a] at ok
    contradiction
  | ok u => cases u; rfl

theorem no_fresh {f : Focus} {inv : Invocation} {draft next : Draft} {c : Called}
    (read : (f.resolve inv).run draft = .ok (c, next)) (value : c.witness = true)
    (site : Site) (name : String) (hint : Hint) (k : Focus → Build StepId) :
    (pureCall f site name inv hint k).run draft =
      .error "trace: unexpected fresh witness" := by
  unfold pureCall
  rw [StateT.run_bind, read]
  simp only [Bind.bind, Except.bind, value, ↓reduceIte]
  rfl

run_meta Alaya.Language.audit [``matches_iff, ``logical_only, ``local_trace, ``matched, ``no_fresh]
#print axioms matched
#print axioms no_fresh

private def sameObligation (a b : Obligation) : Bool :=
  a.site == b.site && a.solver == b.solver && a.facts == b.facts && a.authored == b.authored &&
    Protocol.encodeClaim {a.claim with name := ""} == Protocol.encodeClaim {b.claim with name := ""}

/-- Reuse previously checked proof constants only when every judgment,
permission set and source location agrees. The second assembly has its
own kernel check. No solver is called. -/
def strengthen (i : Input) (proof : Program) (after : Plan) (previous out : Name) : MetaM Unit := do
  let .ok before := plan i proof | throwError "trace: malformed logical plan"
  unless before.jobs.size == after.jobs.size do throwError "trace: changed proof obligations"
  let mut rules := []
  let .assemble claim _ assembly := after
    | throwError "trace: expected a runtime composition"
  let deps := assembly.dependencies
  for a in before.jobs, b in after.jobs, n in [:before.jobs.size] do
    unless sameObligation a b && deps.contains (internal b.path) do
      throwError "trace: changed or disconnected obligation {b.path}"
    let source := if before.isDirect then previous else previous ++ Name.mkSimple s!"requirement{n}"
    let c := b.claim
    let r : Rule := ⟨internal b.path, c.params, c.context.close c.target, source⟩
    rules := r :: rules
  let env := {i.basis.env with rules := rules ++ i.basis.env.rules}
  let _ ← install env claim assembly claim.name out

end Svr.Link.Trace
