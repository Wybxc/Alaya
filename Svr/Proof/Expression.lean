import Alaya.Proof.Kernel.Validate
import Svr.Audit

/-! Proof expressions are let-normal forms of evidence, distinct from
the enclosing program and from the backend's numbered derivation. Terms
and types use the same Logic IR as contracts. The scope of a subproof is
named by its introduced binder. -/
namespace Svr.Evidence
open Alaya Alaya.Proof

deriving instance Lean.ToExpr for Edge
deriving instance Lean.ToExpr for Direction

inductive Parameter where
  | arbitrary (ty : RawTy)
  | assume (prop : Raw)
  deriving Repr, BEq, Lean.ToExpr

structure Binder where
  name : String
  within : Option String
  parameter : Parameter
  deriving Repr, BEq, Lean.ToExpr

/-- Proof arguments are expressions bound by let. Hypotheses have their
own lexical namespace. Numeric indices here refer only to de Bruijn
hypotheses, never to instructions in the certificate. -/
inductive Head where
  | premise (index : Nat)
  | localFact (name : String)
  | rule (id : String) (types : List RawTy)
  | lift
  | introduce
  | specialize (values : List Raw)
  | modusPonens
  | both
  | left
  | right
  | witness (proposition value : Raw)
  | eliminate (result : Raw)
  | refl (term : Raw)
  | symm
  | trans
  | congr
  | funext
  | rewrite (direction : Direction) (path : List Edge) (before after : Raw)
  | transport
  | change (proposition : Raw) (fuel : Nat)
  | normalize (fuel : Nat)
  | unfold (id : String) (proposition : Raw)
  | hole (expected : Option Raw)
  deriving Repr, BEq, Lean.ToExpr

structure Binding where
  name : String
  within : Option String
  head : Head
  args : List String
  deriving Repr, BEq, Lean.ToExpr

structure Expression where
  binders : List Binder := []
  lets : List Binding
  result : String
  deriving Repr, BEq, Lean.ToExpr

def Expression.HoleFree (e : Expression) : Prop :=
  ∀ b ∈ e.lets, ∀ expected, b.head ≠ .hole expected

def Head.apply (head : Head) (children : List StepId) : Except String Inference :=
  match head, children with
  | .premise i, [] => .ok (.hyp i)
  | .rule id ts, [] => .ok (.fact id ts)
  | .lift, [a] => .ok (.weaken a)
  | .introduce, [a] => .ok (.intro a)
  | .specialize xs, [a] => .ok (.specialize a xs)
  | .modusPonens, [a,b] => .ok (.apply a b)
  | .both, [a,b] => .ok (.pair a b)
  | .left, [a] => .ok (.first a)
  | .right, [a] => .ok (.second a)
  | .witness p x, [a] => .ok (.witness p x a)
  | .eliminate p, [a,b] => .ok (.casesExists a b p)
  | .refl x, [] => .ok (.refl x)
  | .symm, [a] => .ok (.symm a)
  | .trans, [a,b] => .ok (.trans a b)
  | .congr, [a,b] => .ok (.congr a b)
  | .funext, [a] => .ok (.funext a)
  | .rewrite dir path x y, [a] => .ok (.rewrite a dir path x y)
  | .transport, [a,b] => .ok (.transport a b)
  | .change p fuel, [a] => .ok (.convert p a fuel)
  | .normalize fuel, [a] => .ok (.beta a fuel)
  | .unfold id p, [a] => .ok (.unfold id p a)
  | .hole _, _ => .error "evidence: unfilled hole"
  | .localFact name, _ => .error s!"evidence: unresolved local fact {name}"
  | _, _ => .error "evidence: wrong number of proof arguments"

def Parameter.extension : Parameter → Extension
  | .arbitrary a => .variableOf a
  | .assume p => .assumption p

def resolve (names : List String) (name : String) : Except String Nat :=
  if name ∈ names then .ok (names.idxOf name) else .error s!"evidence: unknown name {name}"

def context (names : List String) : Option String → Except String ScopeId
  | none => .ok 0
  | some name => do return (← resolve names name) + 1

def Binder.lower (scopes : List String) (b : Binder) : Except String Scope := do
  return ⟨← context scopes b.within, b.parameter.extension⟩

def Binding.lower (scopes names : List String) (b : Binding) : Except String Step := do
  let scope ← context scopes b.within
  let args ← b.args.mapM (resolve names)
  return ⟨scope, ← b.head.apply args⟩

def Expression.header (e : Expression) : Except String (List String × List String) := do
  let scopes := e.binders.map Binder.name
  let names := e.lets.map Binding.name
  unless scopes.Nodup ∧ names.Nodup do throw "evidence: duplicate name"
  return (scopes, names)

/-- Deterministic elaboration with no access to a solver or a theorem
catalog. The Alaya checker still requires earlier dependencies, exact
scope edges, authorized rules, typed arguments and the specified root. -/
def elaborate (e : Expression) : Except String Proof.Certificate := do
  let (scopes, names) ← e.header
  let frames ← e.binders.mapM (Binder.lower scopes)
  let steps ← e.lets.mapM (Binding.lower scopes names)
  return ⟨frames.toArray, steps.toArray, ← resolve names e.result⟩

end Svr.Evidence
