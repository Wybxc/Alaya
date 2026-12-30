import Alaya.Proof.Kernel.Translate
import Alaya.Transform.Reduction

/-! Forward checking of an acyclic proof. Every rule computes its result.
No instruction accepts a goal on the authority of the proof producer. -/

namespace Alaya.Proof
open Lean

structure Node where
  scope : ScopeId
  statement : Raw
  proof : Expr

structure State (s : Signature) where
  resolver : Resolver s
  tr : Translation
  allowed : Std.TreeMap Alaya.Id (Rule × Expr)
  frames : Array Frame
  nodes : Array Node := #[]

structure AtStep (s : Signature) extends State s where
  scope : ScopeId
  frame : Frame
  vars : Ctx s tr.params.size

namespace AtStep

variable {s : Signature} (c : AtStep s)

def value (x : Raw) : Except String Expr := c.tr.term c.frame.depth c.frame.vars x
def ty (a : RawTy) : Except String Expr := c.tr.type c.frame.depth a

def typeOf (t : Raw) : Except String RawTy := do
  let x ← (c.resolver.check _ c.vars t).mapError Wire.diagnostic
  return x.ty.erase

def asType (a : RawTy) (t : Raw) : Except String Unit := do
  let expected ← (a.checkUsing c.resolver.types c.tr.params.size).mapError Wire.diagnostic
  let _ ← (c.resolver.checkAs _ c.vars t expected).mapError Wire.diagnostic
  return ()

def node (i : StepId) : Except String Node := do
  let some p := c.nodes[i]? | throw s!"reference: step {i} must precede this step"
  return p

def same (i : StepId) : Except String Node := do
  let p ← c.node i
  unless p.scope == c.scope do throw s!"scope: step {i} belongs to another context"
  return p

def discharge (i : StepId) : Except String (Extension × Raw × Expr) := do
  let p ← c.node i
  let some child := c.frames[p.scope]? | throw "scope: unknown child"
  let some ext := child.origin | throw "scope: cannot discharge the root"
  unless ext.parent == c.scope do throw "scope: expected a direct child"
  let some a := child.binders.head? | throw "scope: missing binder"
  return (ext.extension, p.statement, mkLambda `x .default a p.proof)

def normal (p : Raw) (fuel : Nat) : Except String Raw := do
  let t ← (c.resolver.checkAs _ c.vars p .prop).mapError Wire.diagnostic
  match t.val.normalize fuel with
  | .normal result => return result.erase
  | .exhausted _ => throw "beta: insufficient reduction budget"

private def splitApp (args : List Raw) : Raw → Raw × List Raw
  | .app f x => splitApp (x :: args) f
  | t => (t, args)

/-- A definition is closed over mathematical variables. Substitution of
its polymorphic lambda under a quantifier cannot capture a variable.
Expand only the one requested name. A recursive call in the result of
a constructor equation may therefore keep its original name. -/
private def delta (d : SpecFn) : Raw → Except String Raw
  | .const name ts => do
    if name != d.id then return .const name ts
    unless ts.length == d.typeParams do throw s!"unfold: type arity of {name}"
    (d.expression.instantiateTypes ts).mapError Wire.diagnostic
  | .var i => pure (.var i)
  | .app f x => do return .app (← delta d f) (← delta d x)
  | .lam t b => do return .lam t (← delta d b)

def expand (id : Alaya.Id) (p : Raw) : Except String Raw := do
  let some d := c.tr.definitions[id]? | throw s!"unfold: unknown definition {id}"
  if let .ok (_,lhs,_) := equation p then
    if let (.const name _,_) := splitApp [] lhs then
      if name == id && d.transparency == .transparent then
        c.asType .prop p
        return ← c.normal (← delta d p) 4096
  let (.const name ts, args) := splitApp [] p | throw s!"unfold: expected {id}"
  unless name == id do throw s!"unfold: expected {id}, got {name}"
  unless ts.length == d.typeParams do throw s!"unfold: type arity of {id}"
  let body ← (d.expression.instantiateTypes ts).mapError Wire.diagnostic
  c.normal (args.foldl Raw.app body) 4096

private def symmetric (a x y h : Expr) : Expr :=
  mkApp4 (mkConst ``Eq.symm [.one]) a x y h

/-- Build a congruence proof for one explicitly located occurrence. Binder
crossings use a child scope followed by function extensionality. -/
def rewrite (i : StepId) (dir : Direction) (path : List Edge) (before after : Raw) :
    Except String (Raw × Expr) := do
  let p ← c.same i
  let (a, l, r) ← equation p.statement
  let (x, y) := if dir == .forward then (l, r) else (r, l)
  let (actual, expected) ← replaceAt before path y
  unless actual == x do throw "rewrite: selected term or direction does not match"
  unless after == expected do throw "rewrite: wrong output"
  let b ← c.typeOf before
  let (_, context) ← replaceAt (shift 1 0 before) path (.var 0)
  let h ← if dir == .forward then pure p.proof
    else pure (symmetric (← c.ty a) (← c.value l) (← c.value r) p.proof)
  let e := mkApp6 (mkConst ``congrArg [.one, .one]) (← c.ty a) (← c.ty b)
    (← c.value x) (← c.value y) (← c.value (.lam a context)) h
  return (equality b before after, e)

def infer : Inference → Except String (Raw × Expr)
  | .fact id ts => do
    let some (r, thm) := c.allowed[id]? | throw s!"permission: rule {id} is not allowed"
    unless ts.length == r.params do throw s!"instantiation: type arity of {id}"
    for t in ts do
      let _ ← (t.checkUsing c.resolver.types c.tr.params.size).mapError Wire.diagnostic
    let p ← (r.statement.instantiateTypes ts).mapError Wire.diagnostic
    return (p, mkAppN thm (← ts.toArray.mapM c.ty))
  | .hyp i => do
    let some p := c.frame.ctx.hypotheses[i]? | throw s!"scope: no assumption {i}"
    let some j := c.frame.hyps[i]? | throw "scope: missing proof slot"
    return (p, mkBVar j)
  | .weaken i => do
    let p ← c.node i
    let some ext := c.frame.origin | throw "scope: cannot weaken into the root"
    unless p.scope == ext.parent do throw "scope: expected the immediate parent"
    let t := match ext.extension with
      | .variableOf _ => shift 1 0 p.statement
      | .assumption _ => p.statement
    return (t, p.proof.liftLooseBVars 0 1)
  | .intro i => do
    let (ext, body, h) ← c.discharge i
    match ext with
    | .variableOf a => return (all a body, h)
    | .assumption p => return (binary "Imp" p body, h)
  | .specialize i args => do
    let p ← c.same i
    let mut goal := p.statement
    let mut proof := p.proof
    for x in args do
      let (a, body) ← binder "Forall" goal
      c.asType a x
      proof := mkApp proof (← c.value x)
      goal := openBinder x 0 0 body
    return (goal, proof)
  | .apply i j => do
    let f ← c.same i
    let x ← c.same j
    let (p, q) ← binaryArgs "Imp" f.statement
    unless p == x.statement do throw "application: wrong premise"
    return (q, mkApp f.proof x.proof)
  | .pair i j => do
    let a ← c.same i
    let b ← c.same j
    return (binary "And" a.statement b.statement,
      mkApp4 (mkConst ``And.intro) (← c.value a.statement) (← c.value b.statement) a.proof b.proof)
  | .first i => do
    let p ← c.same i
    let (a, b) ← binaryArgs "And" p.statement
    return (a, mkApp3 (mkConst ``And.left) (← c.value a) (← c.value b) p.proof)
  | .second i => do
    let p ← c.same i
    let (a, b) ← binaryArgs "And" p.statement
    return (b, mkApp3 (mkConst ``And.right) (← c.value a) (← c.value b) p.proof)
  | .witness goal x i => do
    let p ← c.same i
    let (a, body) ← binder "Exists" goal
    c.asType a x
    unless openBinder x 0 0 body == p.statement do throw "existence: wrong witness or premise"
    return (goal, mkApp4 (mkConst ``Exists.intro [.one]) (← c.ty a)
      (← c.value (.lam a body)) (← c.value x) p.proof)
  | .casesExists i j result => do
    let p ← c.same i
    let k ← c.same j
    let (a, body) ← binder "Exists" p.statement
    unless k.statement == all a (binary "Imp" body (shift 1 0 result)) do
      throw "existence: branch must discharge the witness and its assumption"
    return (result, mkApp5 (mkConst ``Exists.elim [.one]) (← c.ty a)
      (← c.value (.lam a body)) (← c.value result) p.proof k.proof)
  | .refl t => do
    let a ← c.typeOf t
    return (equality a t t, mkApp2 (mkConst ``Eq.refl [.one]) (← c.ty a) (← c.value t))
  | .symm i => do
    let h ← c.same i
    let (a, x, y) ← equation h.statement
    return (equality a y x, symmetric (← c.ty a) (← c.value x) (← c.value y) h.proof)
  | .trans i j => do
    let h ← c.same i
    let k ← c.same j
    let (a, x, y) ← equation h.statement
    let (b, u, z) ← equation k.statement
    unless a == b && y == u do throw "transitivity: endpoints differ"
    return (equality a x z, mkApp6 (mkConst ``Eq.trans [.one]) (← c.ty a)
      (← c.value x) (← c.value y) (← c.value z) h.proof k.proof)
  | .congr i j => do
    let h ← c.same i
    let k ← c.same j
    let (.arr dom cod, f, g) ← equation h.statement | throw "congruence: expected functions"
    let (a, x, y) ← equation k.statement
    unless a == dom do throw "congruence: wrong domain"
    return (equality cod (.app f x) (.app g y), mkApp8 (mkConst ``congr [.one, .one])
      (← c.ty a) (← c.ty cod) (← c.value f) (← c.value g)
      (← c.value x) (← c.value y) h.proof k.proof)
  | .funext i => do
    let (.variableOf dom, eq, h) ← c.discharge i | throw "extensionality: expected a variable"
    let (cod, x, y) ← equation eq
    let f := Raw.lam dom x
    let g := Raw.lam dom y
    let a ← c.ty dom
    let b := mkLambda `x .default a ((← c.ty cod).liftLooseBVars 0 1)
    return (equality (.arr dom cod) f g,
      mkApp5 (mkConst ``funext [.one, .one]) a b (← c.value f) (← c.value g) h)
  | .rewrite i dir path before after => c.rewrite i dir path before after
  | .transport i j => do
    let eq ← c.same i
    let h ← c.same j
    let (.prop, p, q) ← equation eq.statement | throw "transport: expected equality of propositions"
    unless h.statement == q do throw "transport: wrong premise"
    return (p, mkApp4 (mkConst ``Eq.mpr [.zero]) (← c.value p) (← c.value q) eq.proof h.proof)
  | .convert p i fuel => do
    let h ← c.same i
    unless (← c.normal p fuel) == (← c.normal h.statement fuel) do
      throw "conversion: propositions have different normal forms"
    return (p, h.proof)
  | .beta i fuel => do
    let h ← c.same i
    return (← c.normal h.statement fuel, h.proof)
  | .unfold id goal i => do
    let h ← c.same i
    let target ← c.expand id goal
    unless target == h.statement do
      -- Nested calls to the same definition can occur in the arguments
      -- of an equation. Compare them under the same conversion.
      let some d := c.tr.definitions[id]? | throw s!"unfold: unknown definition {id}"
      unless (equation goal).isOk && d.transparency == .transparent &&
          target == (← c.normal (← delta d h.statement) 4096) do
        throw s!"unfold: premise differs from {id}'s body"
    return (goal, h.proof)

end AtStep
end Alaya.Proof
