import Lean.Meta.Check
import Alaya.Module.Manifest

/-! Generate Lean expressions using the native names in a manifest.
The generated expression is a candidate whose meaning can be proved separately. -/

namespace Alaya.Reflection
open Lean Meta

private def objectConst (native : String) : MetaM Expr := do
  let name := native.toName
  unless (← getEnv).contains name do throwError "unknown native object {name}"
  mkConstWithFreshMVarLevels name

mutual
def emitType (m : Manifest) : RawTy → MetaM Expr
  | .param i => throwError "free type parameter {i} in closed translation"
  | .prop => pure (mkSort .zero)
  | .arr a b => do return .forallE .anonymous (← emitType m a) (← emitType m b) .default
  | .ctor id args => do
    let some d := m.types.find? (·.id == id) | throwError "unknown type {id}"
    return mkAppN (← objectConst d.native) (← emitTypes m args)

def emitTypes (m : Manifest) : RawArgs → MetaM (Array Expr)
  | .nil => pure #[]
  | .cons a as => do return #[← emitType m a] ++ (← emitTypes m as)
end

/-- Emit a candidate. Callers handling raw input should check it against the signature first. -/
def emit (m : Manifest) : Raw → MetaM Expr
  | .var i => pure (.bvar i)
  | .const id args => do
    let some d := m.consts.find? (·.id == id) | throwError "unknown constant {id}"
    return mkAppN (← objectConst d.native) (← args.toArray.mapM (emitType m))
  | .app f x => do return mkApp (← emit m f) (← emit m x)
  | .lam a body => do return .lam `x (← emitType m a) (← emit m body) .default

end Alaya.Reflection
