import Lean
import Alaya.Library.Prelude
import Alaya.Typing.Checker

/-! Both translators are *candidate generators*. Neither is an inference rule.
A client proves a separate equation against the checked, fixed source. -/
namespace Alaya.Reflection
open Lean Elab Term Meta

private def objectConst (native : String) : CoreM Expr := do
  let name := native.toName
  let some info := (← getEnv).find? name | throwError "unknown native object {name}"
  return mkConst name (info.levelParams.map fun _ => Level.zero)

mutual
def emitType (m : Manifest) : RawTy → CoreM Expr
  | .param i => throwError "free type parameter {i} in closed translation"
  | .prop => pure (mkSort .zero)
  | .arr a b => do return .forallE .anonymous (← emitType m a) (← emitType m b) .default
  | .ctor id args => do
    let some d := m.types.find? (·.id == id) | throwError "unknown type {id}"
    return mkAppN (← objectConst d.native) (← emitTypes m args)
def emitTypes (m : Manifest) : RawArgs → CoreM (Array Expr)
  | .nil => pure #[]
  | .cons a as => do return #[← emitType m a] ++ (← emitTypes m as)
end

def emit (m : Manifest) : Raw → CoreM Expr
  | .var i => pure (.bvar i)
  | .const id args => do
    let some d := m.consts.find? (·.id == id) | throwError "unknown constant {id}"
    return mkAppN (← objectConst d.native) (← args.toArray.mapM (emitType m))
  | .app f x => do return mkApp (← emit m f) (← emit m x)
  | .lam a body => do return .lam `x (← emitType m a) (← emit m body) .default

/-- Evaluate only syntax. The resulting expression still goes through Lean's kernel. -/
elab "native% " source:term:arg : term => do
  let raw ← unsafe evalTerm Raw (mkConst ``Raw) source
  match typeOf Prelude.sig raw with
  | .error e => throwError "IR rejected before generation: {repr e}"
  | .ok _ => emit Prelude.lib.manifest raw

private partial def reflectTy (m : Manifest) (e : Expr) : MetaM RawTy := do
  let e := e.consumeMData
  if e.isProp then return .prop
  if let .forallE _ a b _ := e then
    if b.hasLooseBVars then throwError "dependent object types are outside Logic IR"
    return .arr (← reflectTy m a) (← reflectTy m b)
  let some k := e.getAppFn.constName? | throwError "unsupported type {e}"
  let some d := m.types.find? (fun d => d.native.toName == k) |
    throwError "type {k} is not registered"
  return .con d.id (← e.getAppArgs.toList.mapM (reflectTy m))

private def numeral (n : Nat) : MetaM Raw := do
  if n > 4096 then throwError "literal exceeds the unary numeral limit"
  return (List.range n).foldl (fun t _ => .app (.const "Nat.succ") t) (.const "Nat.zero")

/-- Reification of the monomorphic, closed fragment. Reject unsupported syntax. -/
partial def reify (m : Manifest) (input : Expr) : MetaM Raw := do
  let e := input.consumeMData
  match e with
  | .bvar i => return .var i
  | .lam _ dom body _ => return .lam (← reflectTy m dom) (← reify m body)
  | .letE _ dom x body _ =>
    return .letE (← reflectTy m dom) (← reify m x) (← reify m body)
  | .forallE _ dom body _ =>
    let a ← reflectTy m dom
    return .app (.const "Forall" [a]) (.lam a (← reify m body))
  | .lit (.natVal n) => numeral n
  | _ =>
    let some k := e.getAppFn.constName? | throwError "unsupported application {e}"
    let args := e.getAppArgs
    if k == ``OfNat.ofNat && args.size == 3 && args[0]!.isConstOf ``Nat then
      let some n := args[1]!.rawNatLit? | throwError "nonliteral OfNat"
      return ← numeral n
    if (k == ``HAdd.hAdd || k == ``HMul.hMul) && args.size == 6 then
      let op := if k == ``HAdd.hAdd then "Nat.add" else "Nat.mul"
      unless ← isDefEq (mkAppN e.getAppFn (args.take 4)) (mkConst op.toName) do
        throwError "unsupported arithmetic instance"
      return .app (.app (.const op) (← reify m args[4]!)) (← reify m args[5]!)
    let (id, numTypes) ← match k with
      | ``Exists => pure ("Exists", 1)
      | ``Eq => pure ("Eq", 1)
      | _ => do
        let some d := m.consts.find? (fun d => d.native.toName == k) |
          throwError "unregistered native symbol {k}"
        pure (d.id, d.params)
    if args.size < numTypes then throwError "missing type arguments for {id}"
    let ts ← (args.take numTypes).toList.mapM (reflectTy m)
    let mut t := Raw.const id ts
    for x in args.extract numTypes args.size do t := .app t (← reify m x)
    return t

mutual
private def quoteType : RawTy → Expr
  | .prop => mkConst ``RawTy.prop
  | .param i => mkApp (mkConst ``RawTy.param) (toExpr i)
  | .arr a b => mkApp2 (mkConst ``RawTy.arr) (quoteType a) (quoteType b)
  | .ctor id as => mkApp2 (mkConst ``RawTy.ctor) (toExpr id) (quoteArgs as)
private def quoteArgs : RawArgs → Expr
  | .nil => mkConst ``RawArgs.nil
  | .cons t ts => mkApp2 (mkConst ``RawArgs.cons) (quoteType t) (quoteArgs ts)
end

private def quoteRaw : Raw → Expr
  | .var i => mkApp (mkConst ``Raw.var) (toExpr i)
  | .const id args =>
    let a := Lean.mkConst ``RawTy
    let xs := args.foldr (fun x r => mkApp3 (mkConst ``List.cons [.zero]) a (quoteType x) r)
      (mkApp (mkConst ``List.nil [.zero]) a)
    mkApp2 (mkConst ``Raw.const) (toExpr id) xs
  | .app f x => mkApp2 (mkConst ``Raw.app) (quoteRaw f) (quoteRaw x)
  | .lam a b => mkApp2 (mkConst ``Raw.lam) (quoteType a) (quoteRaw b)

elab "reify% " source:term:arg : term => do
  let e ← instantiateMVars (← elabTermAndSynthesize source none)
  let raw ← reify Prelude.lib.manifest e
  match typeOf Prelude.sig raw with
  | .error err => throwError "reified IR failed checking: {repr err}"
  | .ok _ => return quoteRaw raw

end Alaya.Reflection
