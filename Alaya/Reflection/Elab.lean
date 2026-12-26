import Lean.Elab.Deriving.ToExpr
import Lean.Elab.Eval
import Alaya.Module.Registry
import Alaya.Typing.Checker
import Alaya.Reflection.Unquote
import Alaya.Reflection.Quote

/-! Reflection notation parameterized by a closed library expression. -/

namespace Alaya.Reflection
open Lean Elab Term Meta

deriving instance Lean.ToExpr for RawTy, RawArgs
deriving instance Lean.ToExpr for Raw

private def signatureOf (lib : TSyntax `term) : TermElabM Signature := do
  let stx ← `(Library.sig $lib)
  let s ← unsafe evalTerm Signature (mkConst ``Signature) stx
  if let .error e := s.validateIds then
    throwErrorAt lib "invalid reflection signature: {repr e}"
  return s

private def checkedType (s : Signature) (raw : Raw) : TermElabM RawTy := do
  match typeOf s raw with
  | .error e => throwError "Alaya rejected the expression: {repr e}"
  | .ok ty => return ty

/-- `unquote%[lib] input` emits a Lean expression after checking a closed raw term. -/
elab "unquote%[" lib:term "] " source:term:arg : term => do
  let s ← signatureOf lib
  let raw ← unsafe evalTerm Raw (mkConst ``Raw) source
  let ty ← checkedType s raw
  let candidate ← unquote s.manifest raw
  let expected ← unquoteType s.manifest ty
  Meta.check candidate
  Meta.check expected
  unless ← isDefEq (← inferType candidate) expected do
    throwErrorAt source "native expression has the wrong type, expected {expected}"
  instantiateMVars candidate

/-- `quote%[lib] expr` returns raw syntax checked against the selected signature. -/
elab "quote%[" lib:term "] " source:term:arg : term => do
  let s ← signatureOf lib
  let e ← instantiateMVars (← elabTermAndSynthesize source none)
  let raw ← Reflection.quote s.manifest e
  let _ ← checkedType s raw
  return toExpr raw

end Alaya.Reflection
