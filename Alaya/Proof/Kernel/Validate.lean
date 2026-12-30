import Alaya.Proof.Kernel.Rules
import Alaya.Reflection.ToExpr

/-! Compile a certificate in order and ask the Lean kernel to check the
resulting proof against a proposition fixed independently by the caller. -/

namespace Alaya.Proof
open Lean

deriving instance Lean.ToExpr for Transparency
deriving instance Lean.ToExpr for SpecFn
deriving instance Lean.ToExpr for Alaya.Proof.LocalContext
deriving instance Lean.ToExpr for Claim

structure Diagnostic where
  phase : String
  message : String
  step : Option StepId := none
  scope : Option ScopeId := none
  deriving Repr

abbrev CheckedResult := Except Diagnostic

private def failure (phase message : String) : Diagnostic := ⟨phase, message, none, none⟩

private def checkFrame {s : Signature} (r : Resolver s) (tr : Translation)
    (frames : Array Frame) (scope : Scope) : Except String Frame := do
  let some parent := frames[scope.parent]? | throw "parent must precede the new scope"
  let n := tr.params.size
  match scope.extension with
  | .variableOf a =>
    let _ ← (a.checkUsing r.types n).mapError Wire.diagnostic
  | .assumption p =>
    let vars ← (parent.ctx.vars.mapM (RawTy.checkUsing r.types n)).mapError Wire.diagnostic
    let _ ← (r.checkAs n vars p .prop).mapError Wire.diagnostic
  let frame ← parent.push tr scope.extension
  return {frame with origin := some scope}

private def checkStep {s : Signature} (st : State s) (x : Step) : Except String Node := do
  let some frame := st.frames[x.scope]? | throw "unknown scope"
  let n := st.tr.params.size
  let vars ← (frame.ctx.vars.mapM (RawTy.checkUsing st.resolver.types n)).mapError Wire.diagnostic
  let ctx : AtStep s := ⟨st, x.scope, frame, vars⟩
  let (p, proof) ← ctx.infer x.rule
  let _ ← (st.resolver.checkAs n vars p .prop).mapError Wire.diagnostic
  return ⟨x.scope, p, proof⟩

/-- Structural verification and term generation. A candidate becomes a theorem
only after `validate` has submitted it to the kernel. -/
def compile {s : Signature} (r : Resolver s) (tr : Translation) (claim : Claim)
    (allowed : Std.TreeMap Alaya.Id (Rule × Expr)) (cert : Certificate) :
    CheckedResult Expr := do
  let root ← (Frame.root tr claim.context).mapError (failure "claim")
  let mut frames := #[root]
  for scope in cert.scopes do
    let frame ← (checkFrame r tr frames scope).mapError fun e =>
      ⟨"scope", e, none, some frames.size⟩
    frames := frames.push frame
  let mut nodes := #[]
  for step in cert.steps do
    let node ← (checkStep ⟨r, tr, allowed, frames, nodes⟩ step).mapError fun e =>
      ⟨"step", e, some nodes.size, some step.scope⟩
    nodes := nodes.push node
  let some final := nodes[cert.conclusion]? | throw (failure "conclusion" "unknown conclusion")
  unless final.scope == 0 do
    throw ⟨"conclusion", "undischarged local context", some cert.conclusion, some final.scope⟩
  unless final.statement == claim.target do
    throw ⟨"conclusion", "target mismatch", some cert.conclusion, some 0⟩
  return root.close claim.params final.proof

/-- Build a candidate declaration for performance measurements and inspection.
This is untrusted input to the kernel. Use `validate` to check it. -/
def candidate (env : Alaya.Proof.Environment) (claim : Claim) (cert : Certificate)
    (name : Name := `Alaya.checked) : MetaM (CheckedResult Declaration) := do
  match env.registry claim with
  | .error e => return .error (failure "declarations" (Wire.diagnostic e))
  | .ok r =>
    if let .error e := claim.context.check r.resolver claim.params claim.target then
      return .error (failure "claim" (Wire.diagnostic e))
    match env.authorize claim.allowed with
    | .error e => return .error (failure "catalog" e)
    | .ok rules =>
      let mut allowed : Std.TreeMap Alaya.Id (Rule × Expr) := ∅
      for (id, rule) in rules do
        let info ← getConstInfo rule.theoremName
        let proof := mkConst info.name (info.levelParams.map fun _ => Level.zero)
        allowed := allowed.insert id (rule, proof)
      let tr ← Translation.build env claim
      match compile r.resolver tr claim allowed cert with
      | .error e => return .error e
      | .ok proof =>
        let type ← Meta.mkAppM ``Claim.holds #[mkConst env.baseName, toExpr claim]
        return .ok (.thmDecl {name, levelParams := [], type, value := proof})

/-- Check a declaration synchronously in a fresh environment, including
when the host has disabled checks for its own declarations. Callers
can discard the result or use the checked successor immediately. -/
def checkedExtension (base : Lean.Environment) (opts : Options) (decl : Declaration) :
    Except Kernel.Exception Lean.Environment :=
  base.addDeclCore (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize
    decl none (doCheck := true)

def kernelReason : Kernel.Exception → String
  | .declTypeMismatch .. => "mismatched obligation"
  | .unknownConstant _ n => s!"unknown constant {n}"
  | .deterministicTimeout => "heartbeat budget"
  | .deepRecursion => "recursion budget"
  | .other s => s
  | .appTypeMismatch .. => "application type mismatch"
  | _ => "bad declaration"

/-- The publisher consumes the checked successor immediately, without a
second kernel reduction of the same judgment. Checking alone leaves the
caller's environment unchanged. -/
def validateAndStage (env : Alaya.Proof.Environment) (claim : Claim) (cert : Certificate)
    (name : Name) : MetaM (CheckedResult (Declaration × Lean.Environment)) := do
  match ← candidate env claim cert name with
  | .error e => return .error e
  | .ok decl =>
    match checkedExtension (← getEnv) (← getOptions) decl with
    | .ok next => return .ok (decl, next)
    | .error e => return .error ⟨"kernel", s!"proof does not establish the original claim ({kernelReason e})",
        some cert.conclusion, some 0⟩

/-- Standalone validation projects the exact declaration checked by the
publishing path. It never installs the staged environment. -/
def validate (env : Alaya.Proof.Environment) (claim : Claim) (cert : Certificate)
    (name : Name := `Alaya.checked) : MetaM (CheckedResult Declaration) := do
  return (← validateAndStage env claim cert name).map Prod.fst

end Alaya.Proof
