import Svr.Program.Function
import Alaya.Language.Linking.Archive

/-! A specification can apply an exported mathematical lemma to expressions
in its input state. The proof checker installs the declaration. The program
checker only instantiates it. Premises of a lemma stay in its type. -/
namespace Svr.Verification
open Svr.Semantics
open Svr.Logic
open Svr.Rust Svr.Program
open Alaya
open Lean

structure Application where
  owner : String
  theoremId : String
  args : List Scalar
  expected : Option Language.Law

/-- Separate the optional arithmetic hints from the actual contract.
The latter can only be obtained by discharging *all* hints at every input. -/
def Function.Assisted (f : Function) (lib : List Provider) (facts : Store → Prop) : Prop :=
  ∀ s, facts s → f.signature.contract.pre s →
    wp (f.body.denote lib s) (f.signature.contract.post s)

theorem Function.close (f : Function) (lib : List Provider) (facts : Store → Prop)
    (evidence : ∀ s, facts s) (proof : Function.Assisted f lib facts) : f.Correct lib :=
  fun s pre => proof s (evidence s) pre

run_meta Alaya.Language.audit [``Function.close]

abbrev Imports := List (String × Language.CheckedModule)

/-- Use the actual direct exports of each replayed archive. Distinct Rust
modules may have the same final name. Keep the full resolved owner as key. -/
def checkImports (basis : Language.Basis) (root : Name) (archives : List (String × Json)) :
    MetaM Imports := do
  let mut imports := []
  for (owner, archive) in archives, i in [:archives.length] do
    let id := (owner.splitOn "::").getLast?.getD ""
    let checked ← try
      Language.Archive.verify basis archive.compress (.num root i) (some id)
    catch ex =>
      throwError "in program library {owner}\n{ex.toMessageData}"
    imports := (owner, checked) :: imports
  return imports

private def Application.prove (use : Application) (imports : Imports) (s : Lean.Expr) :
    MetaM Lean.Expr := do
  let some (_, m) := imports.find? (·.1 == use.owner)
    | throwError "missing proof module {use.owner}"
  let id := (use.owner.splitOn "::").getLast?.getD "" ++ "::" ++ use.theoremId
  let [(law, rule)] := m.exports.filter (·.1.id == id)
    | throwError "{use.owner} does not export {use.theoremId}"
  if let some expected := use.expected then
    unless expected.id == use.theoremId && expected.accepts law do
      throwError "{id} does not match the selected trait implementation"
  unless law.params == 0 && law.result.isNone && law.args.all (·.2 == .con "Int") do
    throwError "{id} must be a monomorphic theorem with integer parameters"
  unless law.args.length == use.args.length do
    throwError "{id} expects {law.args.length} arguments, got {use.args.length}"
  let values := use.args.toArray.map (fun e => mkApp2 (mkConst ``Scalar.eval) s (toExpr e))
  return mkAppN (mkConst rule.theoremName) values

/-- Build a closed pair of terms of types `Store → Prop` and `∀ s, facts s`.
No proposition, proof tactic or Lean declaration name comes from the caller. -/
def factsFor (imports : Imports) (uses : List Application) : MetaM (Lean.Expr × Lean.Expr) :=
  Meta.withLocalDeclD `s (mkConst ``Store) fun s => do
    let mut proof := mkConst ``True.intro
    for use in uses.reverse do
      proof ← Meta.mkAppM ``And.intro #[← use.prove imports s, proof]
    let facts ← Meta.inferType proof
    return (← Meta.mkLambdaFVars #[s] facts, ← Meta.mkLambdaFVars #[s] proof)

end Svr.Verification
