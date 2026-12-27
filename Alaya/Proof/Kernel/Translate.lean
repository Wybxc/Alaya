import Alaya.Proof.Kernel.Problem
import Alaya.Protocol.Wire
import Lean.Meta.AppBuilder

/-! Translate checked expressions and local contexts to candidate Lean terms.
Only the verifier's library can supply native names. -/

namespace Alaya.Proof
open Lean

/-- Constructor and value names occupy separate namespaces. All values in
the tables are closed. Type parameters may refer to an outer binder. -/
structure Translation where
  constructors : Std.TreeMap Alaya.Id Expr := ∅
  constants : Std.TreeMap Alaya.Id Expr := ∅
  definitions : Std.TreeMap Alaya.Id SpecFn := ∅
  params : Array Expr := #[]

namespace Translation

private def native (name : Name) : MetaM Expr := do
  let decl ← getConstInfo name
  let u := if name == ``Eq || name == ``Exists then Level.one else Level.zero
  return mkConst decl.name (decl.levelParams.map fun _ => u)

mutual
def type (tr : Translation) (depth : Nat) : RawTy → Except String Expr
  | .prop => pure (mkSort .zero)
  | .param i => do
    let some t := tr.params[i]? | throw s!"scope: unknown type parameter {i}"
    return t.liftLooseBVars 0 depth
  | .arr a b => do return .forallE .anonymous (← tr.type depth a) (← tr.type (depth + 1) b) .default
  | .ctor id args => do
    let some ctor := tr.constructors[id]? | throw s!"unknown type {id}"
    return mkAppN ctor (← tr.typeArgs depth args)

def typeArgs (tr : Translation) (depth : Nat) : RawArgs → Except String (Array Expr)
  | .nil => pure #[]
  | .cons a ts => do return #[← tr.type depth a] ++ (← tr.typeArgs depth ts)
end

/-- IR variables count only term binders. Lean bound variables count both
terms and proof hypotheses. A slot records the Lean index of each IR variable. -/
def term (tr : Translation) (depth : Nat) (slots : List Nat) : Raw → Except String Expr
  | .var i => do
    let some j := slots[i]? | throw s!"scope: unbound variable {i}"
    return mkBVar j
  | .const id args => do
    let some fn := tr.constants[id]? | throw s!"missing binding for {id}"
    return mkAppN fn (← args.toArray.mapM (tr.type depth))
  | .app f x => do return mkApp (← tr.term depth slots f) (← tr.term depth slots x)
  | .lam dom body => do
    let value ← tr.term (depth + 1) (0 :: slots.map Nat.succ) body
    return mkLambda `x .default (← tr.type depth dom) value

/-- Only the interpreter provides native constant and type names. -/
def ofEnvironment (env : Alaya.Proof.Environment) : MetaM Translation := do
  let mut tr : Translation := {}
  for d in env.types do
    tr := {tr with constructors := tr.constructors.insert d.id (← native d.native.toName)}
  for e in env.base.entries do
    if let some name := e.decl.native then
      tr := {tr with constants := tr.constants.insert e.decl.id (← native name.toName)}
  return tr

/-- Rebuild transparent bodies from the declarations in dependency order. -/
def withDefinitions (base : Translation) (defs : List SpecFn) : MetaM Translation := do
  let mut tr := base
  for f in defs do
    let params := (Array.range f.typeParams).map fun i => mkBVar (f.typeParams - 1 - i)
    let bound := {tr with params}
    let .ok body := bound.term 0 [] f.expression | throwError "bad definition {f.id}"
    let fn := params.foldl (fun t _ => mkLambda `A .default (mkSort Level.one) t) body
    tr := {tr with
      constants := tr.constants.insert f.id fn
      definitions := tr.definitions.insert f.id f}
  return tr

/-- No expression from a proof file is evaluated as Lean code. -/
def build (env : Alaya.Proof.Environment) (claim : Claim) : MetaM Translation := do
  let base ← ofEnvironment env
  let tr ← base.withDefinitions claim.definitions
  let mut params := #[]
  for i in [:claim.params] do
    let size := mkNatLit claim.params
    let h := mkApp2 (mkConst ``Eq.refl [.one]) (mkConst ``Bool) (mkConst ``Bool.true)
    params := params.push (mkApp4 (mkConst ``typeAt) size (mkNatLit i) h (mkBVar 0))
  return {tr with params}

end Translation

structure Frame where
  origin : Option Scope := none
  ctx : Alaya.Proof.LocalContext := {}
  vars : List Nat := []
  hyps : List Nat := []
  binders : List Expr := []
  depth : Nat := 0

namespace Frame

def push (frame : Frame) (tr : Translation) (ext : Extension) : Except String Frame := do
  let vars := frame.vars.map Nat.succ
  let hyps := frame.hyps.map Nat.succ
  let (ty, xs, hs) ← match ext with
    | .variableOf a => do pure (← tr.type frame.depth a, 0 :: vars, hyps)
    | .assumption p => do pure (← tr.term frame.depth frame.vars p, vars, 0 :: hyps)
  return ⟨none, frame.ctx.extend ext, xs, hs, ty :: frame.binders, frame.depth + 1⟩

def root (tr : Translation) (ctx : Alaya.Proof.LocalContext) : Except String Frame := do
  let mut frame : Frame := {}
  for a in ctx.vars.reverse do frame ← frame.push tr (.variableOf a)
  for p in ctx.hypotheses.reverse do frame ← frame.push tr (.assumption p)
  return frame

def close (frame : Frame) (n : Nat) (e : Expr) : Expr :=
  let body := frame.binders.foldl (fun t a => mkLambda `x .default a t) e
  mkLambda `η .default (mkApp (mkConst ``TyEnv) (mkNatLit n)) body

end Frame

end Alaya.Proof
