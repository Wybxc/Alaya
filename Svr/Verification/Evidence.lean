import Svr.VC.Point
import Svr.Semantics.Scalar
import Alaya.Language.Linking.Meaning

/-! A specification can apply an exported mathematical lemma to expressions
in its input state. The proof checker installs the declaration. The program
checker only instantiates it. Premises of a lemma stay in its type. -/
namespace Svr.Verification
open Svr.Semantics
open Svr.Rust Svr.Spec
open Alaya
open Lean

abbrev Imports := List (String × Language.Archive.Linked)

/-- Use the actual direct exports of each replayed archive. Distinct Rust
modules may have the same final name. Keep the full resolved owner as key. -/
def checkImports (basis : Language.Basis) (root : Name) (archives : List (String × Json)) :
    MetaM Imports := do
  let mut imports := []
  for (owner, archive) in archives, i in [:archives.length] do
    let id := (owner.splitOn "::").getLast?.getD ""
    let checked ← try
      Language.Archive.link basis archive.compress (.num root i) (some id)
    catch ex =>
      throwError "in program library {owner}\n{ex.toMessageData}"
    imports := (owner, checked) :: imports
  return imports

/-- Only a direct export from the rustc-resolved owner supplies a body.
The kernel checks the interpretation before any application at a program point. -/
def exportedDefinition (basis : Language.Basis) (imports : Imports)
    (owner name : String) (out : Name) : MetaM Lean.Expr := do
  let some (_, m) := imports.find? (·.1 == owner)
    | throwError "missing proof module {owner}"
  let id := (owner.splitOn "::").getLast?.getD "" ++ "." ++ name
  m.meaning basis id out

def exported (imports : Imports) (owner name : String) :
    MetaM (Language.Law × Proof.Rule) := do
  let some (_, m) := imports.find? (·.1 == owner)
    | throwError "missing proof module {owner}"
  let id := (owner.splitOn "::").getLast?.getD "" ++ "::" ++ name
  let [entry] := m.exports.filter (·.1.id == id)
    | throwError "{owner} does not export {name}"
  return entry

private def proveApplication (use : LogicalApplication) (imports : Imports) (s : Lean.Expr) :
    MetaM Lean.Expr := do
  let (law,rule) ← exported imports use.owner use.theoremId
  let id := law.id
  if let some expected := use.expected then
    unless expected.id == use.theoremId && expected.accepts law do
      throwError "{id} does not match the selected trait implementation"
  unless law.params == 0 && law.result.isNone && law.args.all (·.2 == .con "Int") do
    throwError "{id} must be a monomorphic theorem with integer parameters"
  unless law.args.length == use.args.length do
    throwError "{id} expects {law.args.length} arguments, got {use.args.length}"
  let values := use.args.toArray.map (fun e => mkApp2 (mkConst ``Scalar.eval) s (toExpr e))
  return mkAppN (mkConst rule.theoremName) values

/-- Build a closed pair of terms of types `Values → Prop` and `∀ s, facts s`.
No proposition, proof tactic or Lean declaration name comes from the caller. -/
def factsFor (imports : Imports) (uses : List LogicalApplication) : MetaM (Lean.Expr × Lean.Expr) :=
  Meta.withLocalDeclD `s (mkConst ``Values) fun s => do
    let mut proof := mkConst ``True.intro
    for use in uses.reverse do
      proof ← Meta.mkAppM ``And.intro #[← proveApplication use imports s, proof]
    let facts ← Meta.inferType proof
    return (← Meta.mkLambdaFVars #[s] facts, ← Meta.mkLambdaFVars #[s] proof)

/-- A BI proof exported by Alaya is instantiated with the same cell map
as the local assertion. Its conclusion has to be definitionally equal to
the requested entailment for *all* models and observations. -/
private def derive (imports : Imports) (request : VC.Application) (src dst : SpatialFormula) :
    MetaM Lean.Expr := do
  let (law,rule) ← exported imports request.owner request.law
  let target := mkApp2 (mkConst ``Svr.Logic.Spatial.Checkpoint.Entails) (toExpr src) (toExpr dst)
  Meta.forallBoundedTelescope target (some 4) (whnfType := true) fun xs conclusion => do
    let #[carrier,bi,cell,s] := xs | throwError "invalid spatial judgment"
    let arguments := request.args.toArray.map fun p =>
      mkApp5 (mkConst ``Svr.Logic.Spatial.View.denote) carrier bi cell s (toExpr p)
    let proof := mkAppN (mkConst rule.theoremName) (#[carrier,bi] ++ arguments)
    try
      Meta.check proof
      unless ← Meta.isDefEq (← Meta.inferType proof) conclusion do failure
    catch _ =>
      throwError "{law.id} does not establish the requested spatial entailment"
    Meta.mkLambdaFVars xs proof

private def localTheorem (imports : Imports) (owner name : String)
    (args hypotheses : List Scalar) (goal : Scalar) : MetaM Lean.Expr := do
  let (law, rule) ← exported imports owner name
  unless law.params == 0 && law.result.isNone &&
      law.args.map Prod.snd == [.arr (.con "Nat") (.con "Int")] &&
      law.requires.length == hypotheses.length do
    throwError "{law.id} has the wrong local theorem signature"
  Meta.withLocalDeclD `s (mkConst ``Values) fun s => do
    let snapshot := mkApp2 (mkConst ``values) s (toExpr args)
    let applied := mkApp (mkConst rule.theoremName) (mkApp (mkConst ``Values.get) snapshot)
    let target := mkApp3 (mkConst ``VC.given) s (toExpr goal) (toExpr hypotheses)
    Meta.check applied
    unless ← Meta.isDefEq (← Meta.inferType applied) target do
      throwError "{law.id} does not prove this local claim with the selected premises"
    Meta.mkLambdaFVars #[s] applied

def markerEvidence (imports : Imports) (pc : Point) (steps : VC.Steps) : MetaM Lean.Expr := do
  let mut proof := mkConst ``True.intro
  for step in steps.reverse do
    let checked ← try
      match step with
      | .via input goal request => derive imports request input.formula goal
      | .proved goal hs owner name args => localTheorem imports owner name args hs goal
      | _ => continue
    catch e => throwError "proof! at {pc}: {e.toMessageData}"
    proof ← Meta.mkAppM ``And.intro #[checked,proof]
  return proof

end Svr.Verification
