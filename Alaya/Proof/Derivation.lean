import Alaya.Typing.Instantiation

/-! A first-order proposal for a single goal. Contexts, goals and applicable
rules are reconstructed by the verifier. No search state is part of the format. -/

namespace Alaya.Proof

inductive Edge where
  | fn | arg
  deriving Repr, BEq

inductive Direction where
  | forward | backward
  deriving Repr, BEq

abbrev StepId := Nat
abbrev ScopeId := Nat

/-- Scope zero belongs to the verifier. Each extension has one earlier parent. -/
inductive Extension where
  | variableOf (ty : RawTy)
  | assumption (proposition : Raw)
  deriving Repr

structure Scope where
  parent : ScopeId
  extension : Extension
  deriving Repr

/-- A forward, proof-producing calculus. Each operation synthesizes its conclusion.
No datatype, arithmetic theory or tactic has a privileged instruction. -/
inductive Inference where
  | fact (id : Id) (types : List RawTy := [])
  | hyp (index : Nat)
  | weaken (proof : StepId)
  | intro (body : StepId)
  | specialize (proof : StepId) (args : List Raw)
  | apply (implication premise : StepId)
  | pair (left right : StepId)
  | first (proof : StepId)
  | second (proof : StepId)
  | witness (goal value : Raw) (proof : StepId)
  | casesExists (existence branch : StepId) (result : Raw)
  | refl (term : Raw)
  | symm (proof : StepId)
  | trans (left right : StepId)
  | congr (functions arguments : StepId)
  | funext (body : StepId)
  | rewrite (proof : StepId) (direction : Direction) (path : List Edge) (before after : Raw)
  /-- Given P = Q and a proof of Q, conclude P. -/
  | transport (equality proof : StepId)
  /-- Change the statement only up to checked β-equivalence. -/
  | convert (goal : Raw) (proof : StepId) (fuel : Nat)
  | beta (proof : StepId) (fuel : Nat)
  | unfold (id : Id) (goal : Raw) (proof : StepId)
  deriving Repr

structure Step where
  scope : ScopeId := 0
  rule : Inference
  deriving Repr

/-- Step IDs are zero-based positions. Any number of later steps may share
one earlier proof. The designated conclusion must be in the root scope. -/
structure Certificate where
  scopes : Array Scope := #[]
  steps : Array Step
  conclusion : StepId
  deriving Repr

def Inference.references : Inference → List StepId
  | .fact .. | .hyp .. | .refl .. => []
  | .weaken i | .intro i | .specialize i _ | .first i | .second i | .witness _ _ i
  | .symm i | .funext i | .rewrite i .. | .convert _ i _ | .beta i _ | .unfold _ _ i => [i]
  | .apply i j | .pair i j | .casesExists i j _ | .trans i j | .congr i j | .transport i j => [i, j]

/-- Slice an already validated DAG at its conclusion. All submitted steps are
subject to the allowlist. Only ancestors of the conclusion are reported here.
These are direct library references, not an audit of theorems' axioms. -/
def Certificate.dependencies (c : Certificate) : List Id := _root_.Id.run do
  let mut live := (Array.replicate c.steps.size false).setIfInBounds c.conclusion true
  let mut ids : Std.TreeSet Id := ∅
  for k in [:c.steps.size] do
    let i := c.steps.size - 1 - k
    if live[i]?.getD false then
      if let some step := c.steps[i]? then
        for p in step.rule.references do live := live.setIfInBounds p true
        if let .fact name _ := step.rule then ids := ids.insert name
  return ids.toList

/-- Raise free variables while respecting local binders. -/
def shift (byN : Nat) (cutoff : Nat) : Raw → Raw
  | .var i => .var (if i < cutoff then i else i + byN)
  | .const id ts => .const id ts
  | .lam a t => .lam a (shift byN (cutoff + 1) t)
  | .app f x => .app (shift byN cutoff f) (shift byN cutoff x)

/-- Open a binder with a term in an environment extended by `extra` locals.
Induction replaces one list binder with two constructor fields. -/
def openBinder (arg : Raw) (extra : Nat := 0) (depth : Nat := 0) : Raw → Raw
  | .var i =>
    if i < depth then .var i
    else if i == depth then shift depth 0 arg
    else .var (i - 1 + extra)
  | .const id ts => .const id ts
  | .lam a t => .lam a (openBinder arg extra (depth + 1) t)
  | .app f x => .app (openBinder arg extra depth f) (openBinder arg extra depth x)

def all (a : RawTy) (p : Raw) : Raw := .app (.const "Forall" [a]) (.lam a p)
def binary (op : Id) (p q : Raw) : Raw := .app (.app (.const op) p) q
def binaryArgs (op : Id) : Raw → Except String (Raw × Raw)
  | .app (.app (.const id []) p) q =>
    if op == id then .ok (p, q) else .error s!"expected {op}"
  | _ => .error s!"expected {op}"

def equality (a : RawTy) (l r : Raw) : Raw := .app (.app (.const "Eq" [a]) l) r

def equation : Raw → Except String (RawTy × Raw × Raw)
  | .app (.app (.const "Eq" [a]) l) r => .ok (a, l, r)
  | _ => .error "expected an equality"

def binder (op : Id) : Raw → Except String (RawTy × Raw)
  | .app (.const id [a]) (.lam b t) =>
    if id == op && a == b then .ok (a, t) else .error s!"expected {op}"
  | _ => .error s!"expected {op}"

/-- Only applications can be crossed. Open a quantifier explicitly first. -/
def replaceAt (t : Raw) (path : List Edge) (replacement : Raw) :
    Except String (Raw × Raw) :=
  match path, t with
  | [], _ => .ok (t, replacement)
  | .fn :: rest, .app f x => do
    let (before, after) ← replaceAt f rest replacement
    return (before, .app after x)
  | .arg :: rest, .app f x => do
    let (before, after) ← replaceAt x rest replacement
    return (before, .app f after)
  | _, _ => .error "rewrite: invalid application path"

end Alaya.Proof
