import Alaya.Language.Planning.Plan

/-! An independent interpretation of author requirements. This pass
interprets lexical binders and contract applications. It has no proof
steps, tactic state, pending goals or access to solver answers. -/
namespace Alaya.Language
open Alaya Alaya.Proof

deriving instance Lean.ToExpr for Site
deriving instance Lean.ToExpr for Hint
deriving instance Lean.ToExpr for Law
deriving instance Lean.ToExpr for Invocation
deriving instance Lean.ToExpr for Split
deriving instance Lean.ToExpr for Code
deriving instance Lean.ToExpr for Program
deriving instance Lean.ToExpr for Obligation
deriving instance Lean.ToExpr for Constructor
deriving instance Lean.ToExpr for Family

deriving instance DecidableEq for Edge, Direction, Alaya.Evidence.Parameter, Alaya.Evidence.Binder,
  Alaya.Evidence.Head, Alaya.Evidence.Binding, Alaya.Evidence.Expression, Authored

namespace Intent

structure Header where
  name : String
  statement : Raw
  /-- Contracts separate the preconditions from an implication in
  the postcondition. Raw library rules use the ordinary logical spine. -/
  form : Option (Nat × Bool)
  deriving Repr, Lean.ToExpr

structure Registry where
  rules : List Header
  families : List Family
  defaults : List String
  catalog : List String
  joins : List CompositionRule
  symbols : List (String × Nat × RawTy)
  definitions : List SpecFn
  covers : List (String × Nat × List (String × Nat))
  ambient : LocalContext
  external : List String
  deriving Repr, Lean.ToExpr

/-- An observable requirement. No solver can choose the proposition,
binders, global permissions, strategy or source site after this point. -/
structure Requirement where
  name : String
  site : Site
  role : String
  solver : String
  allowed : List String
  params : Nat
  definitions : List SpecFn
  variables : List RawTy
  facts : List String
  hypotheses : List Raw
  target : Raw
  authored : Option Authored
  deriving Repr, Lean.ToExpr, BEq, DecidableEq

def Requirement.claim (e : Requirement) : Claim where
  name := e.name
  allowed := e.allowed
  definitions := e.definitions
  params := e.params
  context := ⟨e.variables, e.hypotheses⟩
  target := e.target

def Requirement.ofJob (o : Obligation) : Requirement :=
  ⟨o.claim.name, o.site, o.role, o.solver, o.claim.allowed, o.claim.params,
    o.claim.definitions, o.claim.context.vars, o.facts, o.claim.context.hypotheses, o.claim.target, o.authored⟩

/-- The environment maps lexical names to Alaya terms in the current
binder context. A pure let creates no new logical variable. -/
structure Context where
  path : String
  params : Nat
  vars : List RawTy := []
  terms : List Raw := []
  locals : List Header := []
  recursive : Option (Header × Nat × List Raw) := none
  witness : Bool := false
  facts : List (String × Raw) := []
  goal : Raw := .const "True"
  boundary : Boundary := {}

def Context.afterEvidence (g : Context) : Context :=
  {g with
    locals := g.locals.filter (!g.boundary.blocks.contains ·.name)
    boundary.blocks := []}

def Context.restrict (g : Context) (h : Hint) : Context :=
  match h.usingOnly with
  | none => g
  | some ids =>
    let known := g.facts.map Prod.fst ++ g.locals.map Header.name
    {g with
      facts := g.facts.filter (ids.contains ·.1)
      locals := g.locals.filter (ids.contains ·.name)
      boundary.rules := ids.filter fun id => !known.contains id && g.boundary.permits id}

def Context.down (g : Context) (tag : String) :=
  {g with path := g.path ++ "/" ++ tag}

/-- Types arrive in source order. Contexts place the newest binder first. -/
private def Context.raise (g : Context) (types : List RawTy) : Context :=
  let n := types.length
  {g with
    vars := types.reverse ++ g.vars
    terms := g.terms.map (shift n 0)
    facts := g.facts.map fun (name, p) => (name, shift n 0 p)
    locals := g.locals.map fun d => {d with statement := shift n 0 d.statement}
    recursive := g.recursive.map fun (d, k, args) =>
      ({d with statement := shift n 0 d.statement}, k, args.map (shift n 0))
    goal := shift n 0 g.goal}

def Context.bind (g : Context) (types : List RawTy) : Context :=
  let t := g.raise types
  {t with terms := (List.range types.length).map Raw.var ++ t.terms}

def Context.grant (g : Context) (law : Law) : Except String Context := do
  let s ← fill g.terms 0 law.statement
  let d : Header := ⟨law.id, s, some (law.requires.length, law.result.isSome)⟩
  return {g with locals := d :: g.locals}

def Context.beginLaw (g : Context) (law : Law) : Except String Context := do
  let target ← fill g.terms 0 law.goal
  let facts ← law.requires.mapM fun (name, p) => do return (name, ← fill g.terms 0 p)
  return {g with goal := target, facts := facts.reverse ++ g.facts, witness := law.result.isSome}

private def expose (name : String) : Raw → List (String × Raw)
  | .app (.app (.const "And" []) a) b =>
    (name, binary "And" a b) :: (expose (name ++ ".left") a ++ expose (name ++ ".right") b)
  | p => [(name, p)]

def Context.require (g : Context) (r : Registry) (site : Site) (role : String)
    (hint : Hint) (target : Raw) : Requirement :=
  let localNames := g.facts.map Prod.fst ++ g.locals.map Header.name
  let policy := match hint.usingOnly with
    | none => (if hint.linked then r.catalog else r.defaults).filter g.boundary.permits
    | some ids => ids.filter fun i => !localNames.contains i && g.boundary.permits i
  let hypotheses := g.facts.flatMap fun (name, p) =>
    if hint.usingOnly.all (·.contains name) then expose name p else []
  let locals := hypotheses ++ g.locals.filterMap fun d =>
    if g.boundary.capture hint d.name then some (d.name, d.statement) else none
  ⟨g.path ++ "/" ++ role, site, role, hint.solver, policy, g.params, r.definitions,
    g.vars, locals.map Prod.fst, locals.map Prod.snd, target, hint.author g.terms (g.boundary.rules.getD r.defaults)⟩

/-- Read the types of data binders from the registered constructor.
Type arguments may refer to the theorem's own type parameters. -/
private def Registry.lookup (r : Registry) (id : String) (ts : List RawTy) :
    Except String RawTy := do
  let some (_, n, type) := r.symbols.find? (·.1 == id) | throw s!"intent: no symbol {id}"
  unless n == ts.length do throw s!"intent: type arity of {id}"
  (type.instantiate ts).mapError Wire.diagnostic

/-- This independent type computation is needed for non-variable
scrutinees such as a predicate applied to a freshly bound head. The
Alaya checker still checks every imported and generated judgment. -/
private def infer (r : Registry) (vars : List RawTy) : Raw → Except String RawTy
  | .var i => do
    let some t := vars[i]? | throw "intent: variable out of range"
    return t
  | .const name ts => r.lookup name ts
  | .app f x => do
    let .arr a b ← infer r vars f | throw "intent: application of a non-function"
    let t ← infer r vars x
    unless a = t do throw "intent: wrong argument type"
    return b
  | .lam a b => do return .arr a (← infer r (a :: vars) b)

private def fields : RawTy → List RawTy × RawTy
  | .arr a b =>
    let (xs, y) := fields b
    (a :: xs, y)
  | other => ([], other)

private def destruct (r : Registry) (type : RawTy) (label : String) (arity : Nat) :
    Except String (List RawTy × Raw × List Nat) := do
  let .ctor name ts := type | throw "intent: expected an inductive type"
  let some family := r.families.find? (·.id == name) | throw s!"intent: no family {name}"
  let some c := family.cases.find? (·.label == label) | throw s!"intent: no case {label}"
  let (args, out) := fields (← r.lookup c.id ts.list)
  unless c.fields == arity && args.length == arity do throw "intent: incorrect pattern slots"
  unless out = type do throw "intent: wrong constructor result"
  return (args, (arguments arity).foldl Raw.app (.const c.id ts.list), c.recursive)

/-- Check binder types by structural equality. This also reduces in
kernels using an older Alaya with opaque boolean type comparison. -/
def quantified (op : String) : Raw → Except String (RawTy × Raw)
  | .app (.const id [a]) (.lam b t) =>
    if id = op ∧ a = b then .ok (a, t) else .error "intent: wrong binder type"
  | _ => .error "intent: expected a quantified formula"

private def instantiate (p : Raw) : List Raw → Except String Raw
  | [] => .ok p
  | x :: xs => do
    let (_, body) ← quantified "Forall" p
    instantiate (openBinder x 0 0 body) xs

private def Context.application (g : Context) (r : Registry) (call : Invocation)
    (extra : List Raw := []) : Except String (Raw × Nat × Bool) := do
  let lookup : Except String Header := do
    let some d := (g.locals ++ r.rules).find? (·.name == call.id)
      | throw s!"intent: unknown signature {call.id}"
    unless g.locals.any (·.name == call.id) || g.boundary.permits call.id ||
        (!extra.isEmpty && call.id == "proof.if") do
      throw s!"intent: unavailable rule {call.id}"
    return d
  let args ← call.arguments.mapM (fill g.terms 0)
  let d ← match g.recursive with
    | some (d, key, fields) =>
      if d.name == call.id then do
        let some arg := args[key]? | throw "intent: no decreasing argument"
        unless fields.any (fun term => decide (term = arg)) do
          throw "intent: recursive argument is not a field"
        pure d
      else lookup
    | none => lookup
  let s ← (d.statement.instantiateTypes call.types).mapError Wire.diagnostic
  let p ← instantiate s (args ++ extra)
  if let some kind := d.form then return (p, kind)
  let (k, result) := stripPremises p
  return (p, k, (quantified "Exists" result).isOk)

private def implications (p : Raw) (count : Nat) :
    Except String (List Raw × Raw) := do
  let mut rest := p
  let mut needed := []
  for _ in [:count] do
    let (goal, cont) ← binaryArgs "Imp" rest
    needed := goal :: needed
    rest := cont
  return (needed.reverse, rest)

private def premises (g : Context) (r : Registry) (site : Site) (hint : Hint)
    (pre : List Raw) : List Requirement :=
  pre.zipIdx.map fun (prop, i) => g.require r site s!"pre{i}" (hint.forPremise i) prop

private def introFields (p : Raw) : Nat → Except String (List RawTy × Raw)
  | 0 => .ok ([], p)
  | n+1 => do
    let (a, b) ← quantified "Forall" p
    let (types, tail) ← introFields b n
    return (a :: types, tail)

/-- With structural induction, all other parameters are introduced
inside the branch. The original parameter denotes that constructor
applied to its fields, even under subsequent nested binders. -/
private def pattern (r : Registry) (g : Context) (d : Law) (label : String)
    (arity : Nat) : Except String Context := do
  let some key := d.decreases | throw "intent: not an induction"
  let some (_, type) := d.args[key]? | throw "intent: missing family"
  let (types, value, recFields) ← destruct r type label arity
  let generalized := (d.args.take key ++ d.args.drop (key+1)).map Prod.snd
  let n := generalized.length
  let fieldValues := (List.range arity).map fun i => Raw.var (n+i)
  let args := (List.range n).map Raw.var
  let bound := args.take (n-key) ++ [shift n 0 value] ++ args.drop (n-key)
  let scope := g.raise (types ++ generalized)
  let entry ← Context.beginLaw {scope with terms := bound ++ scope.terms} d
  let recursiveArgs ← recFields.mapM fun i => do
    let some v := fieldValues.reverse[i]? | throw "intent: bad recursive field"
    return v
  let s ← fill scope.terms 0 d.statement
  let header : Header := ⟨d.id, s, some (d.requires.length, d.result.isSome)⟩
  return {entry with terms := fieldValues ++ entry.terms, recursive := some (header, key, recursiveArgs)}

/-- Plain matching introduces an equality and the fields. It cannot
introduce the induction hypotheses granted by a recursive contract. -/
private def plain (g : Context) (r : Registry) (subject : Raw) (label : String)
    (arity : Nat) : Except String Context := do
  let e ← fill g.terms 0 subject
  let type ← infer r g.vars e
  let (types, value, _) ← destruct r type label arity
  let child := g.bind types
  let eq := equality type (shift arity 0 e) value
  return {child with facts := ("", eq) :: child.facts}

private def alternatives (g : Context) (r : Registry) (inv : Invocation) (n : Nat) :
    Except String (List Raw × List (String × Nat × Context)) := do
  let some (name, count, labels) := r.covers.find? (·.1 == inv.id)
    | throw s!"intent: missing case labels for {inv.id}"
  unless count == n do throw "intent: incorrect number of cover premises"
  let (s, _, _) ← g.application r inv [g.goal]
  let (pre, tail) ← implications s n
  let (arms, conclusion) ← implications tail labels.length
  unless conclusion = g.goal do throw s!"intent: {name} changed the goal"
  let cases ← (labels.zip arms).mapM fun ((label, arity), body) => do
    let (types, premise) ← introFields body arity
    let child := (g.down label).bind types
    let (assume, target) ← binaryArgs "Imp" premise
    unless target = child.goal do throw s!"intent: wrong continuation in {label}"
    return (label, arity, {child with facts := ("", assume) :: child.facts})
  return (pre, cases)

abbrev Walk := Context → Option Law → Code → Except String (List Requirement)

/-- Compute coverage and the input to each branch from the eliminator,
outer context and labels. No branch body participates in this operation. -/
structure CaseScope where
  required : List Requirement
  child : String → Nat → String → Except String Context

def caseScope (r : Registry) (g : Context) (inductiveLaw : Option Law) (site : Site)
    (mode : Split) (labels : List String) : Except String CaseScope := do
  let (pre, cases, hint) ← match mode with
    | .value _ => pure ([], [], ({} : Hint))
    | .cover inv k h => do
      unless h.proofs.isEmpty || h.proofs.length == k do
        throw "intent: wrong number of cover proofs"
      let (pre, cases) ← alternatives g r inv k
      pure (pre, cases, h)
  let expected ← match mode with
    | .cover .. => pure (cases.map Prod.fst)
    | .value x => do
      let ty ← match inductiveLaw with
        | none => do infer r g.vars (← fill g.terms 0 x)
        | some d => do
          let some k := d.decreases | throw "intent: missing key"
          let some (_, ty) := d.args[k]? | throw "intent: missing subject"
          pure ty
      let .ctor id _ := ty | throw "intent: invalid subject"
      let some family := r.families.find? (·.id == id) | throw "intent: unknown family"
      pure (family.cases.map Constructor.label)
  unless expected.length == labels.length &&
      expected.all (fun id => (labels.filter (· == id)).length == 1) do
    throw "intent: missing or repeated branch"
  let openCase (label : String) (arity : Nat) (name : String) : Except String Context := do
    let branch := g.down label
    let scope ← match mode, inductiveLaw with
      | .value _, some d => pattern r branch d label arity
      | .value x, none => plain branch r x label arity
      | .cover .., _ => do
        let some (_, _, selected) := cases.find? (fun (l, k, _) => l == label && k == arity)
          | throw s!"intent: unknown case {label}"
        pure selected
    let child ← if name.isEmpty then pure scope else do
      if inductiveLaw.isSome then throw "intent: no equation in induction"
      let ("", premise) :: tail := scope.facts | throw "intent: no branch premise"
      if tail.any (·.1 == name) then throw "intent: duplicate branch binder"
      pure {scope with facts := (name, premise) :: tail}
    return child.afterEvidence
  return ⟨premises g r site hint pre, openCase⟩

def CaseScope.arm (s : CaseScope) (visit : Walk) :
    String × Nat × String × Code → Except String (List Requirement)
  | (label, arity, name, body) => do
    visit (← s.child label arity name) none body

def CaseScope.read (s : CaseScope) (visit : Walk) (arms : Arms) :
    Except String (List Requirement) := do
  let branches ← arms.mapM (s.arm visit)
  return s.required ++ branches.flatten

def enter (visit : Walk) (g : Context) (d : Law) (body : Code) :
    Except String (List Requirement) := do
  if let some i := d.decreases then
    let g := {g with recursive := none}
    let .eliminate _ (.value (.var j)) _ := body | throw "intent: expected a structural match"
    unless i + j + 1 == d.args.length do throw "intent: wrong structural subject"
    return ← visit g (some d) body
  visit (← (g.bind (d.args.map Prod.snd)).beginLaw d) none body

def single (hint : Hint) : Except String Unit := do
  if hint.proofs.length > 1 then throw "intent: a single obligation takes one proof"

/-- A call, including a structural invocation, exposes the new
context only after computing its preconditions and result binder. -/
structure CallScope where
  required : List Requirement
  child : Context

def callScope (r : Registry) (g : Context) (site : Site) (name : String)
    (call : Invocation) (hint : Hint) : Except String CallScope := do
  let (s, k, returns) ← g.application r call
  if r.external.contains call.id then
    if let some ids := hint.usingOnly then
      unless ids.contains call.id do throw s!"intent: public call {call.id} is not allowed"
      let captured := g.facts.map Prod.fst ++ g.locals.map Header.name
      unless ids.Nodup && ids.all (fun id => !id.isEmpty &&
          (captured.contains id || (r.catalog.contains id && g.boundary.permits id))) do
        throw "intent: invalid lexical permissions"
  unless hint.proofs.isEmpty || hint.proofs.length == k do
    throw "intent: wrong number of precondition proofs"
  let (pre, post) ← implications s k
  let (scope, fact) ← if returns then do
    let (ty, prop) ← quantified "Exists" post
    pure (g.bind [ty], prop)
  else pure (g, post)
  let child := {scope with facts := (name, fact) :: scope.facts}
  return ⟨premises g r site hint pre, child.afterEvidence.down "next"⟩

private theorem bindExcept {α β} {x : Except String α} {k : α → Except String β} {y : β}
    (ok : x >>= k = .ok y) : ∃ a, x = .ok a ∧ k a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a, rfl, ok⟩

/-- The independent source interpreter checks the decreasing argument
after instantiating the lexical environment. -/
theorem required_field {c : Invocation} {g : Context} {header : Header} {key : Nat} {fields : List Raw}
    {profile : Registry} {site : Site} {name : String} {hint : Hint} {scope : CallScope}
    (active : g.recursive = some (header, key, fields)) (named : header.name = c.id)
    (ok : callScope profile g site name c hint = .ok scope) :
    ∃ args, c.arguments.mapM (fill g.terms 0) = .ok args ∧
      ∃ subject ∈ fields, args[key]? = some subject := by
  unfold callScope at ok
  obtain ⟨_, checked, _⟩ := bindExcept ok
  unfold Context.application at checked
  obtain ⟨args, read, h⟩ := bindExcept checked
  simp only [active, named, beq_self_eq_true, ↓reduceIte] at h
  split at h
  · rename_i arg get
    split at h
    · rename_i mem
      obtain ⟨term, present, eq⟩ := List.any_eq_true.mp mem
      exact ⟨args, read, term, present, by rw [get, of_decide_eq_true eq]⟩
    · contradiction
  · contradiction

def walk (r : Registry) : Nat → Walk
  | 0 => fun _ _ _ => .error "intent: nesting limit"
  | n+1 => fun g inductiveLaw code => do
    let visit := walk r n
    let next := fun (s : Context) => visit (s.afterEvidence.down "next") none
    match code with
    | .contract .. => throw "intent: a contract proof cannot replace a continuation"
    | .restrict _ ids body =>
      let captured := g.facts.map Prod.fst ++ g.locals.map Header.name
      unless ids.Nodup && ids.all (fun id => !id.isEmpty &&
          (captured.contains id || (r.catalog.contains id && g.boundary.permits id))) do
        throw "intent: invalid lexical permissions"
      visit (g.restrict {usingOnly := some ids}) none body
    | .conclude site hint =>
      unless g.witness && hint.proofs.length == 1 do throw "intent: expected an existence proof"
      return [g.require r site "exists" hint g.goal]
    | .ret site none hint =>
      single hint
      if g.witness then throw "intent: missing return value"
      return [g.require r site "post" hint g.goal]
    | .ret site (some e) hint =>
      single hint
      unless g.witness do throw "intent: unexpected return value"
      let (_, body) ← quantified "Exists" g.goal
      let value ← fill g.terms 0 e
      return [g.require r site "return" hint (openBinder value 0 0 body)]
    | .letE _ e rest =>
      let value ← fill g.terms 0 e
      next {g with terms := value :: g.terms} rest
    | .establish site name p hint rest =>
      single hint
      let prop ← fill g.terms 0 p
      let tail ← next {g with facts := (name, prop) :: g.facts} rest
      return g.require r site "assert" hint prop :: tail
    | .unpack site name p hint rest =>
      unless hint.proofs.length == 1 do throw "intent: expected one package expression"
      let package ← fill g.terms 0 p
      let (ty, post) ← quantified "Exists" package
      let scope := g.bind [ty]
      let tail ← next {scope with facts := (name, post) :: scope.facts} rest
      return g.require r site "package" hint package :: tail
    | .invoke site name call hint rest =>
      let scope ← callScope r g site name call hint
      let tail ← visit scope.child none rest
      return scope.required ++ tail
    | .subproof _ law body rest =>
      let [hint] := rest.users law.id | throw "intent: unconnected subproof"
      let child := (g.afterEvidence.restrict hint).down law.id
      let sub ← enter visit child law body
      let scope ← g.grant law
      let continuation ← visit {scope.down "next" with
        boundary.blocks := law.id :: scope.boundary.blocks} none rest
      return sub ++ continuation
    | .localLaw _ law body rest =>
      let localProof ← enter visit (g.down law.id) law body
      let continuation ← next (← g.grant law) rest
      return localProof ++ continuation
    | .calc _ lines =>
      if g.witness || lines.isEmpty then throw "intent: missing conclusion"
      let edges ← lines.zipIdx.mapM fun ((site, p, hint), i) => do
        single hint
        return g.require r site s!"line{i}" hint (← fill g.terms 0 p)
      let joins := Calculation.Typed.permitted r.joins fun id =>
        r.catalog.contains id && g.boundary.permits id
      unless Calculation.Typed.checkRows joins g.goal (edges.map Requirement.target) do
        throw "intent: disconnected calculation"
      return edges
    | .eliminate site mode arms => do
      let cases ← caseScope r g inductiveLaw site mode (arms.map Prod.fst)
      cases.read visit arms

def schedule (r : Registry) (p : Program) : Except String (List Requirement) :=
  match p.code with
  | .contract s hint => do
    let [e] := hint.proofs | throw "intent: a contract requires one proof"
    if p.law.decreases.isSome then throw "intent: expected a structural match"
    let args := (List.range r.ambient.vars.length).map Raw.var
    return [⟨p.law.id, s, "contract", hint.solver, hint.usingOnly.getD r.defaults,
      p.law.params, r.definitions, r.ambient.vars, [], r.ambient.hypotheses, p.law.statement,
      some ⟨e, args, true, none⟩⟩]
  | _ =>
    if r.ambient.vars.isEmpty && r.ambient.hypotheses.isEmpty then
      let g : Context := {path := p.law.id, params := p.law.params}
      match p.code.unopened with
      | some body =>
        if p.law.decreases.isSome then .error "intent: unexpected structural annotation"
        else walk r 2048 {g with goal := p.law.statement} none body
      | none => enter (walk r 2048) g p.law p.code
    else .error "intent: unbound section"

private def called : Nat → Code → List String
  | 0, _ => []
  | _+1, .ret .. | _+1, .calc .. | _+1, .contract .. | _+1, .conclude .. => []
  | n+1, .letE _ _ s | n+1, .establish _ _ _ _ s | n+1, .unpack _ _ _ _ s => called n s
  | n+1, .invoke _ _ c _ s => c.id :: called n s
  | n+1, .restrict _ _ body => called n body
  | n+1, .localLaw _ _ body s | n+1, .subproof _ _ body s => called n body ++ called n s
  | n+1, .eliminate _ mode arms =>
    let data := arms.flatMap fun a => called n a.2.2.2
    match mode with
    | .value _ => data
    | .cover c _ _ => c.id :: data

/-- Project only the signatures occurring in this component. No proof
names enter the kernel description of the source requirements. -/
def registry (i : Input) (p : Program) : Registry :=
  let names := called 2048 p.code
  let rules := i.basis.env.rules.filterMap fun r =>
    if names.contains r.id then
      let form := (i.imports.find? (·.id == r.id)).map fun l => (l.requires.length, l.result.isSome)
      some (Header.mk r.id r.statement form)
    else none
  let symbols := i.basis.env.base.sig.consts.map fun d => (d.id, d.scheme.params, d.scheme.body.erase)
  let extra := i.definitions.map fun f => (f.id, f.typeParams, f.type)
  ⟨rules, i.basis.families, i.basis.defaults, i.basis.env.rules.map Rule.id,
    i.basis.composition, extra ++ symbols, i.definitions,
    i.basis.covers.map (fun c => (c.id, c.premises, c.cases)), i.ambient, i.external⟩

def locate (jobs : Array Obligation) (e : Requirement) :
    Except String (Nat × Obligation) := do
  let some (o, index) := jobs.toList.zipIdx.find? (fun (o,_) => o.path == e.name)
    | throw s!"intent: missing {e.name}"
  unless e = Requirement.ofJob o do
    throw s!"intent: wrong obligation {e.name} expected {repr e}, found {repr (Requirement.ofJob o)}"
  return (index, o)

/-- Return jobs in source order, independent of both solver order and
the ordinal assigned to a case by a registered eliminator. -/
def align (r : Registry) (p : Program) (jobs : Array Obligation) :
    Except String (List (Nat × Obligation)) := do
  let ordered ← schedule r p
  unless jobs.size == ordered.length do throw "intent: omitted or added a requirement"
  unless (ordered.map Requirement.name).Nodup do throw "intent: repeated source path"
  ordered.mapM (locate jobs)

end Intent
end Alaya.Language
