import Alaya.Language.IR

namespace Alaya.Language
open Alaya Alaya.Proof

structure Input where
  basis : Basis
  definitions : List SpecFn := []
  /-- Contracts linked before this unit, in public signature order. -/
  imports : List Law := []
  /-- IDs provided by the verifier's public link, held fixed as this
  module checks and installs its own local declarations. -/
  external : List String := []
  /-- Open, verifier-owned context for a single judgment. Modules export
  closed contracts, using their argument / precondition telescope. -/
  ambient : LocalContext := {}
  /-- A concrete trait obligation can be filled by naming a known rule
  of exactly that type. Independent proof goals have no such assignments. -/
  forwarding : List (String × String) := []

structure Draft where
  scopes : Array Scope := #[]
  steps : Array Step := #[]
  jobs : Array Obligation := #[]
  references : List String := []

abbrev Build := StateT Draft (Except String)

def liftResult {α : Type} (r : Except String α) : Build α :=
  match r with
  | .ok x => pure x
  | .error e => throw e

structure RecRef where
  law : Law
  subject : Raw
  index : Nat

structure LocalRef where
  law : Law
  index : Nat

/-- Enter a proof position with no greater visibility than the
enclosing evidence. Binders introduced inside are fresh local facts. -/
structure Boundary where
  rules : Option (List String) := none
  blocks : List String := []

def Boundary.permits (b : Boundary) (name : String) : Bool :=
  b.rules.all (·.contains name)

/-- A fixed catalog and the enclosing lexical mask determine the upper
bound. Neither author references nor solver answers participate. -/
def Boundary.linked (b : Boundary) (catalog : List String) : List String :=
  catalog.filter b.permits

theorem Boundary.mem_linked (b : Boundary) (catalog : List String) (id : String) :
    id ∈ b.linked catalog ↔ id ∈ catalog ∧ b.permits id = true :=
  List.mem_filter

def Boundary.capture (b : Boundary) (hint : Hint) (name : String) : Bool :=
  hint.mentions name && (b.blocks.contains name || hint.usingOnly.all (·.contains name))

structure Focus where
  input : Input
  path : String
  params : Nat
  scope : ScopeId := 0
  ctx : LocalContext := {}
  names : List (Option String) := []
  slots : List Raw := []
  /-- The nearest structural contract stays in scope inside a local proof. -/
  inductionId : Option String := none
  smaller : List RecRef := []
  locals : List LocalRef := []
  current : String
  goal : Raw
  witness : Bool := false
  boundary : Boundary := {}

namespace Focus

def atPath (f : Focus) (tag : String) : Focus := {f with path := f.path ++ "/" ++ tag}

def read (f : Focus) (term : Raw) : Build Raw := liftResult (fill f.slots 0 term)

def mapTerm (f : Focus) (term : Raw) (normalize : Bool) : Build (RawTy × Raw) := do
  let env := f.input.basis.env
  let claim : Claim := { name := f.path, definitions := f.input.definitions, target := term }
  let .ok r := env.registry claim | throw "profile: invalid declarations"
  let ctx ← liftResult <| (f.ctx.vars.mapM (RawTy.checkUsing r.resolver.types f.params)).mapError Wire.diagnostic
  let t ← liftResult <| (r.resolver.check _ ctx term).mapError Wire.diagnostic
  if !normalize then return (t.ty.erase, term)
  match t.term.normalize 4096 with
  | .normal v => return (t.ty.erase, v.erase)
  | .exhausted _ => throw s!"{f.path}: beta fuel exhausted"

def normal (f : Focus) (term : Raw) : Build Raw := do return (← f.mapTerm term true).2
def typeOf (f : Focus) (term : Raw) : Build RawTy := do return (← f.mapTerm term false).1

def extend (f : Focus) (e : Extension) (name : Option String)
    (k : Focus → Build StepId) : Build StepId := do
  let scope := (← get).scopes.size + 1
  modify fun s => {s with scopes := s.scopes.push ⟨f.scope, e⟩}
  let g := {f with scope, ctx := f.ctx.extend e}
  match e with
  | .variableOf _ =>
    k {g with
      goal := shift 1 0 f.goal
      slots := f.slots.map (shift 1 0)
      smaller := f.smaller.map fun r => {r with subject := shift 1 0 r.subject}}
  | .assumption _ =>
    if let some n := name then
      if n != "" && f.names.contains (some n) then throw s!"scope: duplicate fact {n}"
    k {g with
      names := name :: f.names
      smaller := f.smaller.map fun r => {r with index := r.index + 1}
      locals := f.locals.map fun r => {r with index := r.index + 1}}

def emit (f : Focus) (rule : Inference) : Build StepId := do
  let i := (← get).steps.size
  modify fun s => {s with steps := s.steps.push ⟨f.scope, rule⟩}
  if let .fact id _ := rule then
    modify fun s => if s.references.contains id then s else {s with references := id :: s.references}
  return i

def accessible (f : Focus) (id : String) : Build Unit := do
  unless f.boundary.permits id do throw s!"permission: {id} outside enclosing proof"

/-- Generated block proofs are inputs to one instruction. Never let
them become callable lemmas or facts of a sibling subprogram. -/
def afterEvidence (f : Focus) : Focus :=
  {f with
    locals := f.locals.filter (!f.boundary.blocks.contains ·.law.id)
    boundary.blocks := []}

def restrict (f : Focus) (hint : Hint) : Focus :=
  match hint.usingOnly with
  | none => f
  | some ids => {f with
    names := f.names.map fun n => n.filter (ids.contains ·)
    locals := f.locals.filter (ids.contains ·.law.id)
    boundary.rules := ids.filter fun n =>
      f.boundary.permits n && !f.names.contains (some n) && !f.locals.any (·.law.id == n)}

/-- A nested declaration may request a smaller list. It can never
restore a previously hidden rule. A new binder is checked at its own
introduction and need not occur in a surrounding list. -/
def checkPolicy (f : Focus) (ids : List String) : Build Unit := do
  unless ids.Nodup do throw "using: duplicate entry"
  for name in ids do
    if name.isEmpty then throw "using: empty name"
    if f.names.contains (some name) || f.locals.any (·.law.id == name) then continue
    f.accessible name
    let _ ← liftResult (lookupRule f.input.basis.env name)

theorem restrict_rules (f : Focus) (ids : List String) (id : String)
    (h : (f.restrict {usingOnly := some ids}).boundary.permits id = true) :
    id ∈ ids ∧ f.boundary.permits id = true := by
  change ((ids.filter fun n =>
      f.boundary.permits n && !f.names.contains (some n) && !f.locals.any (·.law.id == n)).contains id)
      = true at h
  obtain ⟨inside, ok⟩ := List.mem_filter.mp (List.contains_iff_mem.mp h)
  exact ⟨inside, (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp ok).1).1⟩

/-- Hiding keeps the hypothesis indices intact and masks exactly the
old names absent from the explicit list. -/
theorem restrict_names (f : Focus) (ids : List String) (id : String) :
    some id ∈ (f.restrict {usingOnly := some ids}).names ↔
      some id ∈ f.names ∧ id ∈ ids := by
  change some id ∈ f.names.map (fun n => n.filter (ids.contains ·)) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨n, old, h⟩
    cases n with
    | none => contradiction
    | some x =>
      by_cases mem : x ∈ ids
      · simp [Option.filter, mem] at h
        subst x
        exact ⟨old, mem⟩
      · simp [Option.filter, mem] at h
  · rintro ⟨old, mem⟩
    exact ⟨some id, old, by simp [Option.filter, mem]⟩

theorem restrict_locals (f : Focus) (ids : List String) (l : LocalRef) :
    l ∈ (f.restrict {usingOnly := some ids}).locals ↔
      l ∈ f.locals ∧ l.law.id ∈ ids := by
  change l ∈ f.locals.filter (ids.contains ·.law.id) ↔ _
  simp

def applyProof (f : Focus) (proof : StepId) (args : List Raw) : Build StepId :=
  if args.isEmpty then pure proof else f.emit (.specialize proof args)

def reference (f : Focus) (c : Invocation) : Build StepId := do
  let h ← f.emit (.fact c.id c.types)
  f.applyProof h c.arguments

def useRule (f : Focus) (c : Invocation) : Build (Raw × StepId) := do
  let p ← liftResult <| schema f.input.basis.env c
  return (p, ← f.reference c)

/-- Logical conjunctions can be used as a whole or through their projections.
This does not apply to spatial conjunction. The same permission controls all
projections of a named fact. -/
private def expose (f : Focus) (name : String) (proof : StepId) :
    Raw → Build (List (String × Raw × StepId))
  | .app (.app (.const "And" []) l) r => do
    let a ← f.emit (.first proof)
    let b ← f.emit (.second proof)
    let left ← expose f (name ++ ".left") a l
    let right ← expose f (name ++ ".right") b r
    return (name, binary "And" l r, proof) :: (left ++ right)
  | p => return [(name, p, proof)]

/-- We store a separate closed proof for each request and apply it to
exactly its authorized open context. Hidden IHs are never solved against. -/
def need (f : Focus) (site : Site) (role : String) (p : Raw) (hint : Hint := {}) :
    Build StepId := do
  let id := f.path ++ "/" ++ role
  if hint.proofs.length > 1 then throw s!"evidence: {id} expects one expression"
  if (← get).jobs.any (·.path == id) then throw s!"plan: duplicate obligation {id}"
  let mut allowed := []
  let mut names := []
  let mut hyps := []
  let mut slots := []
  let explicit := hint.usingOnly
  if let some ids := explicit then
    for name in ids do
      if name == "" then throw "using: empty name"
      if f.names.contains (some name) || f.locals.any (·.law.id == name) then continue
      f.accessible name
      let _ ← liftResult (lookupRule f.input.basis.env name)
      if allowed.contains name then throw s!"using: duplicate rule {name}"
      allowed := name :: allowed
    allowed := allowed.reverse
  else
    if hint.linked then
      if hint.proofs.isEmpty then throw "permission: linked access requires an evidence expression"
      allowed := f.boundary.linked (f.input.basis.env.rules.map Rule.id)
    else allowed := f.input.basis.defaults.filter f.boundary.permits
  for prop in f.ctx.hypotheses, name in f.names, i in [:f.names.length] do
    if let some n := name then
      if explicit.all (·.contains n) then
        let isAnd := (binaryArgs "And" prop).isOk
        if isAnd then
          for (label, p, h) in ← f.expose n (← f.emit (.hyp i)) prop do
            names := label :: names
            hyps := p :: hyps
            slots := (some h, i) :: slots
        else
          names := n :: names
          hyps := prop :: hyps
          slots := (none, i) :: slots
  -- Append explicit local contract references after ordinary premises.
  -- Existing de Bruijn assumption positions must stay invariant.
  for r in f.locals do
    if f.boundary.capture hint r.law.id then
      let some prop := f.ctx.hypotheses[r.index]? | throw "scope: stale local contract"
      names := r.law.id :: names
      hyps := prop :: hyps
      slots := (none,r.index) :: slots
  let ctx := {f.ctx with hypotheses := hyps.reverse}
  let claim : Claim := {
    name := id, definitions := f.input.definitions, allowed, params := f.params,
    context := ctx, target := p }
  let env := f.input.basis.env
  let _ ← liftResult <| env.authorize claim.allowed
  let .ok r := env.registry claim | throw "profile: invalid declarations"
  let _ ← liftResult <| (ctx.check r.resolver f.params p).mapError Wire.diagnostic
  let job : Obligation := ⟨site, id, role, hint.solver, names.reverse, claim, hint.author f.slots (f.boundary.rules.getD f.input.basis.defaults)⟩
  modify fun s => {s with jobs := s.jobs.push job}
  let mut root ← f.reference ⟨internal id, (List.range f.params).map RawTy.param, arguments f.ctx.vars.length⟩
  for (projected, i) in slots do
    let premise ← match projected with
      | some h => pure h
      | none => f.emit (.hyp i)
    root ← f.emit (.apply root premise)
  return root

/-- The cut theorem follows from the Alaya execution semantics of establish.
Both child proofs are reachable from the parent, even for unused facts. -/
def cut (f : Focus) (prop : Raw) (checked branch : StepId) : Build StepId := do
  let cont ← f.emit (.intro branch)
  let pair ← f.emit (.pair checked cont)
  let theoremId ← f.reference ⟨"proof.cut", [], [prop, f.goal]⟩
  f.emit (.apply theoremId pair)

def introduce (f : Focus) (e : Extension) (name : Option String)
    (k : Focus → Build StepId) : Build StepId := do
  f.emit (.intro (← f.extend e name k))

end Focus

end Alaya.Language
