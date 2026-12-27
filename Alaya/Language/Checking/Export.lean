import Alaya.Language.IR

/-! Install a checked Alaya judgment for reuse. Native theorem parameters
are separate Type binders. Alaya judgments take a single TyEnv argument.
Both types and the adapter between them are checked by Lean. -/
namespace Alaya.Language
open Lean Alaya Alaya.Proof

def pack (n : Nat) (types : List Type) : TyEnv n :=
  fun i => types[i.val]?.getD Unit

private def native (env : Proof.Environment) (c : Claim) (proof out : Name) :
    MetaM Declaration := do
  let args := (Array.range c.params).map fun i => mkBVar (c.params - 1 - i)
  let tr := { (← Translation.build env c) with params := args }
  let statement := c.context.close c.target
  let .ok type := tr.term 0 [] statement
    | throwError "export: missing native interpretation of {c.name}"
  let typeType := mkSort Level.one
  let list := args.foldr (fun a r => mkApp3 (mkConst ``List.cons [Level.one]) typeType a r)
    (mkApp (mkConst ``List.nil [Level.one]) typeType)
  let η := mkApp2 (mkConst ``pack) (mkNatLit c.params) list
  let value := mkApp (mkConst proof) η
  let bind := fun (f : Name → BinderInfo → Expr → Expr → Expr) (v : Expr) =>
    args.foldl (fun t _ => f `A .default typeType t) v
  return .thmDecl {
    name := out, levelParams := [], type := bind mkForall type,
    value := bind mkLambda value}

/-- Use exactly the environment returned by the kernel for this judgment.
The native export requires its own synchronous check. -/
def publishJudgment (env : Proof.Environment) (claim : Claim) (id : String)
    (name : Name) (ready : Lean.Environment) : MetaM Rule := do
  let raw := name ++ `judgment
  setEnv ready
  let wrapper ← native env claim raw name
  addChecked wrapper
  Alaya.Language.audit [name]
  return ⟨id, claim.params, claim.context.close claim.target, name⟩

/-- Only the checker chooses the claim, import table and destination names.
Installations run in a disposable environment. -/
def install (env : Proof.Environment) (claim : Claim) (evidence : Proof.Certificate)
    (id : String) (name : Name) (site : Option Site := none) : MetaM Rule := do
  match ← validateAndStage env claim evidence (name ++ `judgment) with
  | .error d =>
    let loc := site.map (fun p => s!"{p.line}:{p.column}: ") |>.getD ""
    throwError "{loc}{claim.name} / {d.phase}: {d.message} (step {repr d.step})"
  | .ok (_, ready) => publishJudgment env claim id name ready

end Alaya.Language
