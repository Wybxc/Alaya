import Svr.Proof.Plan

/-! An independent interpretation of author requirements. This pass
interprets lexical binders and contract applications. It has no proof
steps, tactic state, pending goals or access to solver answers. -/
namespace Svr.Proofs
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
  variables : Nat
  target : Raw
  deriving Repr, Lean.ToExpr, BEq

def Requirement.ofJob (o : Obligation) : Requirement :=
  ⟨o.claim.name, o.site, o.role, o.solver, o.claim.allowed, o.claim.params,
    o.claim.context.vars.length, o.claim.target⟩

/-- The environment maps lexical names to Alaya terms in the current
binder context. A pure let creates no new logical variable. -/
structure Context where
  path : String
  params : Nat
  count : Nat := 0
  terms : List Raw := []
  locals : List Header := []
  facts : List String := []
  goal : Raw := .const "True"

private def Context.down (g : Context) (tag : String) :=
  {g with path := g.path ++ "/" ++ tag}

private def Context.raise (g : Context) (n : Nat) : Context :=
  {g with
    count := g.count + n
    terms := g.terms.map (shift n 0)
    locals := g.locals.map fun d => {d with statement := shift n 0 d.statement}
    goal := shift n 0 g.goal}

private def Context.bind (g : Context) (n : Nat) : Context :=
  let t := g.raise n
  {t with terms := (List.range n).map Raw.var ++ t.terms}

private def Context.grant (g : Context) (law : Law) : Except String Context := do
  let s ← fill g.terms 0 law.statement
  let d : Header := ⟨law.id, s, some (law.requires.length, law.result.isSome)⟩
  return {g with locals := d :: g.locals}

private def Context.beginLaw (g : Context) (law : Law) : Except String Context := do
  let target ← fill g.terms 0 law.goal
  return {g with goal := target, facts := law.requires.map Prod.fst ++ g.facts}

private def Context.require (g : Context) (r : Registry) (site : Site) (role : String)
    (hint : Hint) (target : Raw) : Requirement :=
  let policy := match hint.usingOnly with
    | none => r.defaults
    | some ids => ids.filter (fun i => !g.facts.contains i)
  ⟨g.path ++ "/" ++ role, site, role, hint.solver, policy, g.params, g.count, target⟩

/-- The derived BEq on the mutual RawTy/RawArgs syntax is opaque to
kernel reduction. Use the structural decision procedure here. -/
private def quantified (op : String) : Raw → Except String Raw
  | .app (.const id [a]) (.lam b t) =>
    if id = op ∧ a = b then .ok t else .error "intent: wrong binder type"
  | _ => .error "intent: expected a quantified formula"

private def instantiate (p : Raw) : List Raw → Except String Raw
  | [] => .ok p
  | x :: xs => do
    let body ← quantified "Forall" p
    instantiate (openBinder x 0 0 body) xs

private def Context.application (g : Context) (r : Registry) (call : Invocation)
    (extra : List Raw := []) : Except String (Raw × Nat × Bool) := do
  let some d := (g.locals ++ r.rules).find? (·.name == call.id)
    | throw s!"intent: unknown signature {call.id}"
  let s ← (d.statement.instantiateTypes call.types).mapError Wire.diagnostic
  let args ← call.arguments.mapM (fill g.terms 0)
  let p ← instantiate s (args ++ extra)
  if let some kind := d.form then return (p, kind)
  let (k, result) := stripPremises p
  return (p, k, (quantified "Exists" result).isOk)

private def premises (g : Context) (r : Registry) (site : Site) (hint : Hint)
    (p : Raw) (count : Nat) : Except String (List Requirement) := do
  let mut rest := p
  let mut needed := []
  for i in [:count] do
    let (goal, cont) ← binaryArgs "Imp" rest
    needed := g.require r site s!"pre{i}" hint goal :: needed
    rest := cont
  return needed.reverse

/-- With structural induction, all other parameters are introduced
inside the branch. The original parameter denotes that constructor
applied to its fields, even under subsequent nested binders. -/
private def pattern (r : Registry) (g : Context) (d : Law) (label : String)
    (fields : Nat) : Except String Context := do
  let some key := d.decreases | throw "intent: not an induction"
  let some (_, .ctor name types) := d.args[key]? | throw "intent: missing family"
  let some family := r.families.find? (·.id == name) | throw s!"intent: no family {name}"
  let some c := family.cases.find? (·.label == label) | throw s!"intent: no case {label}"
  unless c.fields == fields do throw "intent: incorrect pattern slots"
  let n := d.args.length - 1
  let fieldValues := (List.range fields).map fun i => Raw.var (n+i)
  let constr := fieldValues.reverse.foldl Raw.app (.const c.id types.list)
  let args := (List.range n).map Raw.var
  let bound := args.take (n-key) ++ [constr] ++ args.drop (n-key)
  let scope := g.raise (fields + n)
  let entry ← Context.beginLaw {scope with terms := bound ++ scope.terms} d
  return {entry with terms := fieldValues ++ entry.terms}


private abbrev Walk := Context → Option Law → Code → Except String (List Requirement)

private def enter (visit : Walk) (g : Context) (d : Law) (body : Code) :
    Except String (List Requirement) := do
  if d.decreases.isSome then
    return ← visit (← g.grant d) (some d) body
  visit (← (g.bind d.args.length).beginLaw d) none body

private def walk (r : Registry) : Nat → Walk
  | 0 => fun _ _ _ => .error "intent: nesting limit"
  | n+1 => fun g inductiveLaw code => do
    let visit := walk r n
    let next := fun (s : Context) => visit (s.down "next") none
    match code with
    | .ret site none hint => return [g.require r site "post" hint g.goal]
    | .ret site (some e) hint =>
      let body ← quantified "Exists" g.goal
      let value ← fill g.terms 0 e
      return [g.require r site "return" hint (openBinder value 0 0 body)]
    | .letE _ e rest =>
      let value ← fill g.terms 0 e
      next {g with terms := value :: g.terms} rest
    | .establish site name p hint rest =>
      let prop ← fill g.terms 0 p
      let tail ← next {g with facts := name :: g.facts} rest
      return g.require r site "assert" hint prop :: tail
    | .invoke site name call hint rest =>
      let (s, k, returns) ← g.application r call
      let needed ← premises g r site hint s k
      let scope := if returns then g.bind 1 else g
      let tail ← next {scope with facts := name :: scope.facts} rest
      return needed ++ tail
    | .localLaw _ law body rest =>
      let localProof ← enter visit (g.down law.id) law body
      let continuation ← next (← g.grant law) rest
      return localProof ++ continuation
    | .calc _ lines =>
      lines.zipIdx.mapM fun ((site, p, hint), i) => do
        return g.require r site s!"line{i}" hint (← fill g.terms 0 p)
    | .eliminate site mode arms =>
      let needed ← match mode with
        | .value _ => pure []
        | .cover inv k => do
          let (s, _, _) ← g.application r inv [g.goal]
          premises g r site {} s k
      let branches ← arms.mapM fun (label, fields, body) => do
        let branch := g.down label
        let scope ← match inductiveLaw with
          | some d => pattern r branch d label fields
          | none => pure (branch.bind fields)
        visit scope none body
      return needed ++ branches.flatten

def schedule (r : Registry) (p : Program) : Except String (List Requirement) :=
  enter (walk r 2048) {path := p.law.id, params := p.law.params} p.law p.code

private def called : Nat → Code → List String
  | 0, _ => []
  | _+1, .ret .. | _+1, .calc .. => []
  | n+1, .letE _ _ s | n+1, .establish _ _ _ _ s => called n s
  | n+1, .invoke _ _ c _ s => c.id :: called n s
  | n+1, .localLaw _ _ body s => called n body ++ called n s
  | n+1, .eliminate _ mode arms =>
    let data := arms.flatMap fun a => called n a.2.2
    match mode with
    | .value _ => data
    | .cover c _ => c.id :: data

/-- Project only the signatures occurring in this component. No proof
names enter the kernel description of the source requirements. -/
def registry (i : Input) (p : Program) : Registry :=
  let names := called 2048 p.code
  let rules := i.basis.env.rules.filterMap fun r =>
    if names.contains r.id then
      let form := (i.imports.find? (·.id == r.id)).map fun l => (l.requires.length, l.result.isSome)
      some (Header.mk r.id r.statement form)
    else none
  ⟨rules, i.basis.families, i.basis.defaults⟩

/-- Return jobs in source order, independent of both solver order and
the ordinal assigned to a case by a registered eliminator. -/
def align (r : Registry) (p : Program) (jobs : Array Obligation) :
    Except String (List (Nat × Obligation)) := do
  let ordered ← schedule r p
  unless jobs.size == ordered.length do throw "intent: omitted or added a requirement"
  unless (ordered.map Requirement.name).Nodup do throw "intent: repeated source path"
  ordered.mapM fun e => do
    let some (o, index) := jobs.toList.zipIdx.find? (fun (o,_) => o.path == e.name)
      | throw s!"intent: missing {e.name}"
    unless e == Requirement.ofJob o do
      throw s!"intent: wrong obligation {e.name} expected {repr e}, found {repr (Requirement.ofJob o)}"
    return (index, o)

end Intent
end Svr.Proofs
