import Svr.Link.Interface

/-! Derive a universally quantified continuation for an actual sequence
of runtime calls. An existential witness returned by a logical proof is
insufficient for this use. Every result becomes a universally bound input
and only its callee's postcondition can be assumed. -/
namespace Svr.Link.Trace
open Svr.Proofs Alaya Alaya.Proof Lean

/-- This fragment accepts a prefix of total relational calls followed
by pure proof steps and a return of the actual result. Further value
binders in the suffix must be handled by a richer trace format. -/
def close (h : Interface) (last : Raw) : Code → Except String Code
  | .conclude .. | .contract .. =>
    throw "trace: a proof of existence has no runtime return operand"
  | .ret s (some value) hint => do
    unless value == last do throw "trace: proof returns a different value"
    return .ret s none hint
  | .establish s n p hint rest => return .establish s n p hint (← close h last rest)
  | .invoke s n c hint rest => do
    if h.contracts.any (·.id == c.id) || h.theorems.any (fun t => t.id == c.id && t.result.isSome) then
      throw "trace: unexpected runtime call or fresh witness"
    return .invoke s n c hint (← close h last rest)
  | _ => throw "trace: expected pure steps ending with the actual returned value"

theorem logical_only (h : Interface) (last : Raw) (s : Site) (hint : Hint) :
    close h last (.conclude s hint) =
      .error "trace: a proof of existence has no runtime return operand" ∧
    close h last (.contract s hint) =
      .error "trace: a proof of existence has no runtime return operand" :=
  ⟨rfl,rfl⟩

run_meta Svr.audit [``logical_only]

/-- Turn the trace into a second, stronger law on the same lexical values.
The kernel checks the result against a separately fixed native WP. -/
def generalize (h : Interface) (p : Program) (calls : List Invocation) (last : Raw) :
    Except String Program := do
  if p.law.result.isNone || p.law.decreases.isSome then throw "trace: need a returning client"
  let mut law := p.law
  let mut code := p.code
  for expected in calls do
    let .invoke _ name inv _ rest := code | throw "trace: missing call in proof"
    unless inv == expected do throw "trace: arguments or callee differ from runtime"
    let [d] := h.contracts.filter (·.id == inv.id) | throw s!"trace: missing contract {inv.id}"
    unless d.requires.isEmpty && d.params == 0 && d.args.length == inv.arguments.length do
      throw "trace: expected monomorphic total contract"
    let some ty := d.result | throw "trace: expected a value"
    let post ← fill inv.arguments.reverse 1 d.ensures
    let old := law.requires.map fun (n, q) => (n, shift 1 0 q)
    law := {law with
      args := law.args ++ [(name, ty)]
      requires := old ++ [(name, post)]
      ensures := shift 1 1 law.ensures}
    code := rest
  let body ← close h last code
  let resultLaw := {law with result := none, ensures := openBinder last 0 0 law.ensures}
  return ⟨p.site, resultLaw, body⟩

private def sameObligation (a b : Obligation) : Bool :=
  a.site == b.site && a.solver == b.solver && a.facts == b.facts && a.authored == b.authored &&
    Protocol.encodeClaim {a.claim with name := ""} == Protocol.encodeClaim {b.claim with name := ""}

/-- Reuse previously checked proof constants only when every judgment,
permission set and source location agrees. The second assembly has its
own kernel check. No solver is called. -/
def strengthen (i : Input) (proof runtime : Program) (previous out : Name) : MetaM Unit := do
  let .ok before := plan i proof | throwError "trace: malformed logical plan"
  let .ok after := plan i runtime | throwError "trace: malformed runtime plan"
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
