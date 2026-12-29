import Transforms.Replay.Targets

namespace Transforms.Replay
open Alaya.Proof Lean
abbrev Tree := Laws.Math.Expressions.Expr

deriving instance ToExpr, BEq for Laws.Math.Expressions.Expr

def ruleID := "svr.runtime.simplify.correct/v1"
def theoremName : Name := `Transforms.Runtime.correct

structure Receipt where
  rule : String
  input : Tree
  output : Tree
  depth : Nat

partial def decodeTree (j : Json) : Except String Tree := do
  match (← j.getArr?).toList with
  | [.str "c", n] => return .const (← n.getInt?)
  | [.str "v", n] => return .var (← n.getNat?)
  | [.str "+", l, r] => return .add (← decodeTree l) (← decodeTree r)
  | [.str "*", l, r] => return .mul (← decodeTree l) (← decodeTree r)
  | _ => throw "invalid expression"

def decode (j : Json) : Except String Receipt := do
  let [.str "svr/run/1", .str id, a, b, depth] := (← j.getArr?).toList
    | throw "expected [svr/run/1, rule, input, output, depth]"
  return ⟨id, ← decodeTree a, ← decodeTree b, ← depth.getNat?⟩

def reject (phase msg : String) : Diagnostic := ⟨phase, msg, none, none⟩

/-- These early checks serve diagnostics. The kernel separately checks the
computation, the proof of representability and the actual Claim.holds type. -/
private def inspectRun (claim : Claim) (r : Receipt) : CheckedResult Unit := do
  unless claim.params == 0 && claim.context.vars.isEmpty && claim.context.hypotheses.isEmpty &&
      claim.definitions.isEmpty && claim.allowed == ["Int.add_zero"] do
    throw (reject "profile" "expected closed arithmetic in the standard library")
  unless Runtime.fits r.input && Runtime.fits r.output do
    throw (reject "representation" "outside i64 or 64-bit usize")
  let .ok (ty, body) := binder "Forall" claim.target | throw (reject "target" "expected environment")
  let .ok (result, lhs, rhs) := equation body | throw (reject "target" "expected equation")
  unless ty == envTy && result == .con "Int" && lhs == reflect r.input do
    throw (reject "reification" "input does not reify the original left side")
  match Runtime.run Runtime.simplify r.depth r.input with
  | .error .exhausted => throw (reject "execution" "insufficient depth")
  | .error .invalidMove => throw (reject "execution" "invalid move")
  | .ok actual =>
    unless actual == r.output do throw (reject "execution" "reported output differs from execution")
  unless rhs == reflect r.output do throw (reject "target" "execution does not close the right side")

/-- This path deliberately has no native pre-checks. Even if the diagnostic
pass is bypassed, the kernel has to establish the exact computation and goal. -/
def kernelRun (claim : Claim) (r : Receipt) (name : Name) : MetaM (CheckedResult Lean.Environment) := do
  let a := toExpr r.input
  let n := toExpr r.depth
  let run := mkApp3 (mkConst ``Runtime.run) (mkConst ``Runtime.simplify) n a
  let proof := mkApp6 (mkConst ``Runtime.use_run) (mkConst theoremName) a (toExpr r.output) n
    (← Meta.mkEqRefl (mkConst ``Bool.true)) (← Meta.mkEqRefl run)
  let type ← Meta.mkAppM ``Claim.holds #[mkConst ``Alaya.Collections.lib, toExpr claim]
  let decl := Declaration.thmDecl { name, levelParams := [], type, value := proof }
  match checkedExtension (← getEnv) (← getOptions) decl with
  | .error _ => return .error (reject "kernel" "run evidence does not prove the supplied Alaya claim")
  | .ok ready => return .ok ready

def validateRun (claim : Claim) (j : Json) (name : Name) : MetaM (CheckedResult Lean.Environment) := do
  let .ok r := decode j | return .error (reject "protocol" "malformed receipt")
  unless r.rule == ruleID && (← getEnv).contains theoremName do
    return .error (reject "dependency" "missing implementation theorem")
  if let .error e := inspectRun claim r then return .error e
  kernelRun claim r name

inductive Route where
  | run | rewrite

def validateRequest (route : Route) (claim : Claim) (data : Json) (name : Name) :
    MetaM (CheckedResult (Lean.Environment × List String)) := do
  match route with
  | .run => return (← validateRun claim data name).map fun ready => (ready, [ruleID])
  | .rewrite =>
    match Protocol.decodeCertificate data with
    | .error e => return .error e
    | .ok cert =>
      return (← validateAndStage Catalog.standard claim cert name).map fun (_,ready) =>
        (ready, cert.dependencies)

end Transforms.Replay
