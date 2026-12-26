import Lean.Meta.InferType
import Alaya.Library.Connectives
import Alaya.Module.Manifest

/-! Reify closed Lean expressions using the selected library's native bindings. -/

namespace Alaya.Reflection
open Lean Meta

private def lookupNative {α : Type} (entries : List α) (native : α → Option String)
    (name : Name) : MetaM α := do
  match entries.filter (fun d => (native d).map String.toName == some name) with
  | [d] => return d
  | [] => throwError "unregistered native symbol {name}"
  | _ => throwError "ambiguous native symbol {name}"

private partial def reflectTy (m : Manifest) (input : Expr) : MetaM RawTy := do
  let e := input.consumeMData
  if e.isProp then return .prop
  if let .forallE _ a b _ := e then
    if b.hasLooseBVars then throwError "dependent types cannot be reified"
    return .arr (← reflectTy m a) (← reflectTy m b)
  let some k := e.getAppFn.constName? | throwError "unsupported type {e}"
  let d ← lookupNative m.types (some ∘ TypeDecl.native) k
  return .con d.id (← e.getAppArgs.toList.mapM (reflectTy m))

private def symbol (m : Manifest) (name : Name) (args : List RawTy := []) : MetaM Raw := do
  let d ← lookupNative m.consts Descriptor.native name
  return .const d.id args

private def numeral (m : Manifest) (n : Nat) : MetaM Raw := do
  if n > 4096 then throwError "literal exceeds the unary numeral limit"
  let zero ← symbol m ``Nat.zero
  if n == 0 then return zero
  let succ ← symbol m ``Nat.succ
  return (List.range n).foldl (fun t _ => .app succ t) zero

private partial def quoteAux (m : Manifest) (locals : List FVarId) (input : Expr) : MetaM Raw := do
  let e := input.consumeMData
  match e with
  | .fvar x =>
    let some i := locals.idxOf? x | throwError "free variable {e} in closed expression"
    return .var i
  | .lam name dom body _ =>
    let a ← reflectTy m dom
    withLocalDeclD name dom fun x => do
      return .lam a (← quoteAux m (x.fvarId! :: locals) (body.instantiate1 x))
  | .letE name dom value body _ =>
    let a ← reflectTy m dom
    let v ← quoteAux m locals value
    withLocalDeclD name dom fun x => do
      return .letE a v (← quoteAux m (x.fvarId! :: locals) (body.instantiate1 x))
  | .forallE name dom body _ =>
    if ← Meta.isProp dom then
      if body.hasLooseBVars then throwError "proof-dependent implications cannot be reified"
      let imp ← symbol m ``Logic.implies
      return .app (.app imp (← quoteAux m locals dom)) (← quoteAux m locals body)
    let a ← reflectTy m dom
    let all ← symbol m ``Logic.all [a]
    withLocalDeclD name dom fun x => do
      let p ← quoteAux m (x.fvarId! :: locals) (body.instantiate1 x)
      return .app all (.lam a p)
  | .lit (.natVal n) => numeral m n
  | _ =>
    let head := e.getAppFn.consumeMData
    let some k := head.constName? | do
      let .app f x := e | throwError "unsupported expression {e}"
      return .app (← quoteAux m locals f) (← quoteAux m locals x)
    let args := e.getAppArgs
    if k == ``OfNat.ofNat && args.size == 3 && args[0]!.isConstOf ``Nat then
      let some n := args[1]!.rawNatLit? | throwError "nonliteral OfNat"
      unless ← isDefEq e (mkRawNatLit n) do throwError "unsupported numeral instance"
      return ← numeral m n
    if (k == ``HAdd.hAdd || k == ``HMul.hMul) && args.size == 6 then
      let op := if k == ``HAdd.hAdd then ``Nat.add else ``Nat.mul
      unless ← isDefEq (mkAppN head (args.take 4)) (mkConst op) do
        throwError "unsupported arithmetic instance"
      let f ← symbol m op
      return .app (.app f (← quoteAux m locals args[4]!)) (← quoteAux m locals args[5]!)
    let d ← lookupNative m.consts Descriptor.native k
    if args.size < d.params then throwError "missing type arguments for {d.id}"
    let ts ← (args.take d.params).toList.mapM (reflectTy m)
    let mut t := Raw.const d.id ts
    for x in args.extract d.params args.size do
      t := .app t (← quoteAux m locals x)
    return t

/-- Recover candidate syntax for a closed expression. The caller supplies the native bindings. -/
def quote (m : Manifest) (input : Expr) : MetaM Raw :=
  quoteAux m [] input

end Alaya.Reflection
