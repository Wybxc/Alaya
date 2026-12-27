import Alaya.Language.Basis
import Alaya.Evidence.Expression

/-! First-order proof programs over the Alaya logic. Terms index lexical
value bindings. Logical assumptions use a separate, verifier-owned stack.
No statement in this file grants permission to add an unchecked fact. -/
namespace Alaya.Language
open Alaya Alaya.Proof

structure Site where
  line : Nat
  column : Nat
  deriving Repr, Inhabited, BEq, DecidableEq

structure Hint where
  solver : String := "auto"
  usingOnly : Option (List String) := none
  proofs : List Alaya.Evidence.Expression := []
  /-- The verifier supplies the linked catalog. This is not a set of
  identifiers extracted from the expression. -/
  linked : Bool := false
  deriving Repr, Inhabited, BEq

def Hint.forPremise (h : Hint) (i : Nat) := {h with proofs := h.proofs[i]?.toList}

/-- Preserve the source expression together with its lexical substitution.
Resolving that substitution is part of independent replay. -/
structure Authored where
  expression : Alaya.Evidence.Expression
  values : List Raw
  /-- An unintroduced judgment has no lexical lets. Its term indices and
  premise numbers are already relative to the verifier's ambient context. -/
  judgment : Bool := false
  /-- A hole can have a smaller palette than its enclosing expression. -/
  search : Option (List String) := none
  deriving Repr, BEq, Lean.ToExpr

def Hint.author (h : Hint) (slots : List Raw) (defaults : List String) : Option Authored :=
  h.proofs.head?.map fun e => ⟨e, slots, false, if h.linked then some defaults else none⟩

def Authored.forHole (a : Authored) (allowed : List String) : List String :=
  match a.search with
  | none => allowed
  | some palette => palette.filter (allowed.contains ·)

theorem Authored.hole_subset (a : Authored) (allowed : List String) :
    a.forHole allowed ⊆ allowed := by
  intro id h
  unfold forHole at h
  split at h
  · exact h
  · exact List.contains_iff_mem.mp (List.mem_filter.mp h).2

structure Law where
  id : String
  params : Nat := 0
  args : List (String × RawTy)
  requires : List (String × Raw) := []
  result : Option RawTy := none
  ensures : Raw
  decreases : Option Nat := none
  deriving Repr, BEq

def Law.goal (d : Law) : Raw :=
  match d.result with
  | none => d.ensures
  | some ty => .app (.const "Exists" [ty]) (.lam ty d.ensures)

def Law.statement (d : Law) : Raw :=
  d.args.foldr (fun a p => all a.2 p) (d.requires.foldr (fun h p => binary "Imp" h.2 p) d.goal)

/-- An inline block or a local lemma is a proof of its entire telescope.
A reference is meaningful only at an authored evidence site. -/
def Hint.mentions (h : Hint) (name : String) : Bool :=
  h.proofs.any fun e => e.lets.any fun b => match b.head with
    | .localFact id => id == name
    | _ => false

structure Invocation where
  id : String
  types : List RawTy := []
  arguments : List Raw := []
  deriving Repr, BEq

inductive Split where
  /-- Match an arbitrary value using the registered family. No IH is exposed. -/
  | value (subject : Raw)
  /-- Use a registered cover with argument G following the supplied arguments. -/
  | cover (principle : Invocation) (premises : Nat) (hint : Hint := {})
  deriving Repr

/-- A whole-contract proof binds its arguments and premises in the evidence
expression. A logical return proves the existential in the current branch.
An ordinary return supplies a particular value (or the Unit return). -/
inductive Code where
  | contract (atSite : Site) (hint : Hint)
  /-- Filter captured evidence and rule names at this lexical boundary.
  Later pure binders start inside the boundary. No proof is introduced. -/
  | restrict (atSite : Site) (ids : List String) (body : Code)
  | conclude (atSite : Site) (hint : Hint)
  | ret (atSite : Site) (value : Option Raw) (hint : Hint)
  | letE (atSite : Site) (value : Raw) (rest : Code)
  | establish (atSite : Site) (name : String) (proposition : Raw) (hint : Hint) (rest : Code)
  /-- Check the package expression before entering the universally
  quantified continuation. Only the fact needs a name in this IR. -/
  | unpack (atSite : Site) (name : String) (package : Raw) (hint : Hint) (rest : Code)
  | invoke (atSite : Site) (name : String) (call : Invocation) (hint : Hint) (rest : Code)
  | eliminate (atSite : Site) (mode : Split) (arms : List (String × Nat × String × Code))
  | localLaw (atSite : Site) (law : Law) (body rest : Code)
  | subproof (atSite : Site) (law : Law) (body rest : Code)
  | calc (atSite : Site) (lines : List (Site × Raw × Hint))
  deriving Repr

/-- Determine the unique consuming proof position from the enclosing
instruction. The subprogram cannot choose its own permission boundary. -/
def Code.users (name : String) : Code → List Hint
  | .subproof _ _ _ rest => rest.users name
  | .contract _ h | .conclude _ h | .ret _ _ h | .establish _ _ _ h _ |
      .unpack _ _ _ h _ | .invoke _ _ _ h _ | .eliminate _ (.cover _ _ h) _ =>
    if h.mentions name then [h] else []
  | .calc _ lines => (lines.map (·.2.2)).filter (·.mentions name)
  | _ => []

/-- A whole-contract expression with embedded blocks must still be
checked before opening the telescope. Only administrative introductions
may precede that expression. No instruction in the body can be skipped. -/
def Code.unopened : Code → Option Code
  | .subproof s d body rest => (.subproof s d body ·) <$> rest.unopened
  | .contract s h => if h.proofs.length == 1 then some (.ret s none h) else none
  | _ => none

structure Program where
  site : Site
  law : Law
  code : Code
  deriving Repr

/-- Each mandatory root has an independently determined context and permission
set. Its stable path does not depend on the order in which solvers run. -/
structure Obligation where
  site : Site
  path : String
  role : String
  solver : String
  facts : List String
  claim : Claim
  authored : Option Authored := none
  deriving Repr

def internal (path : String) := "§/" ++ path

/-- A single root needs no cut. In particular its statement must never
be registered as a helper in order to prove itself. -/
inductive Plan where
  | direct (root : Obligation) (closeAs : Option String)
  | assemble (claim : Claim) (jobs : Array Obligation) (assembly : Proof.Certificate)
  deriving Repr

def Plan.claim : Plan → Claim
  | .direct o none => o.claim
  | .direct o (some id) =>
    {o.claim with name := id, context := {}, target := o.claim.context.close o.claim.target}
  | .assemble c .. => c

def Plan.jobs : Plan → Array Obligation
  | .direct o _ => #[o]
  | .assemble _ js _ => js

def Plan.dependencies : Plan → List String
  | .direct .. => []
  | .assemble _ _ d => d.dependencies

def Plan.isDirect : Plan → Bool
  | .direct .. => true
  | .assemble .. => false

structure Answer where
  path : String
  evidence : Proof.Certificate
  deriving Repr

/-- Instantiate lexical slots. This also implements capture-free let
substitution and the passage to the appropriate pattern context. -/
def fill (values : List Raw) (depth : Nat := 0) : Raw → Except String Raw
  | .var i => do
    if i < depth then return .var i
    let some x := values[i - depth]? | throw s!"scope: unbound lexical slot {i - depth}"
    return shift depth 0 x
  | .const id args => return .const id args
  | .app f x => return .app (← fill values depth f) (← fill values depth x)
  | .lam a b => return .lam a (← fill values (depth + 1) b)

def arguments (count : Nat) := (List.range count).reverse.map Raw.var

def specialize (statement : Raw) (values : List Raw) : Except String Raw := do
  let mut t := statement
  for x in values do
    let (_, body) ← binder "Forall" t
    t := openBinder x 0 0 body
  return t

/-- Only previously linked theorems in the given environment are visible. -/
def lookupRule (env : Proof.Environment) (id : String) : Except String Rule := do
  let [r] := env.rules.filter (·.id == id) | throw s!"rule: unknown or ambiguous {id}"
  return r

def schema (env : Proof.Environment) (c : Invocation) : Except String Raw := do
  let r ← lookupRule env c.id
  unless c.types.length == r.params do throw s!"rule: type arity of {c.id}"
  let t ← (r.statement.instantiateTypes c.types).mapError Wire.diagnostic
  specialize t c.arguments

end Alaya.Language
