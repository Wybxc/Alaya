import Svr.Verification.Inline

namespace Svr.Verification
open Svr.Semantics
open Svr.Logic
open Svr.Rust Svr.Program
open Alaya Svr.Spec Lean Lean.Elab

private def install (name : Name) (value : Lean.Expr) : Term.TermElabM Lean.Expr := do
  let type ← Meta.inferType value
  Language.addChecked (.defnDecl {name, levelParams := [], type, value, hints := .abbrev, safety := .safe})
  return mkConst name

-- A registered symbol refers to Int.le or Int.lt directly. Omega
-- recognizes the overloaded relations that appear in program conditions.
private theorem le_iff (a b : Int) : Int.le a b ↔ a ≤ b := Iff.rfl
private theorem lt_iff (a b : Int) : Int.lt a b ↔ a < b := Iff.rfl

/-- The solver can only propose a term of the already constructed goal.
Each previous declaration must pass both the kernel and axiom audit before
its contract can be used in this environment. -/
def verify (basis : Language.Basis) (bundle : Input.Bundle) : Term.TermElabM Json := do
  let imports ← checkImports basis ((← getCurrNamespace) ++ `AlayaProof) bundle.libraries
  let bindings ← Clause.bind basis ((← getCurrNamespace) ++ `AlayaPredicate)
    (bundle.functions.flatMap fun f => f.requires ++ f.ensures)
  let mut providers := []
  let mut linked := mkConst ``Linked.empty
  let mut results := #[]
  for f in bundle.functions do
    let label := f.label
    let lib ← Meta.mkListLit (mkConst ``Provider) providers
    let signature ← f.signature bindings
    let body := mkApp2 (mkConst ``Function.mk) signature (toExpr f.body)
    let goal := mkApp2 (mkConst ``Function.Correct) body lib
    -- The label is a single component beneath our namespace. No lookup
    -- of an existing Lean declaration is performed with a supplied name.
    let name := Name.str ((← getCurrNamespace) ++ `checked) label
    try
      let (ids, names) ← rulesFor basis f.translation.proofs
      let term ← `(by
        unfold Function.Assisted
        intro s facts h
        simp [Alaya.Logic.implies, le_iff, lt_iff, Program.Signature.contract, Code.denote,
          Scalar.eval, Op.apply, fits, bit, update, values, Contract.call, wp_branch, wp_establish,
          wp_return, wp_fail, wp_call, wp_checkpoint] at facts h ⊢
        <;> (repeat' first | apply And.intro | intro) <;> svr_discharge [$ids:str,*] [$names:ident,*])
      let (facts, evidence) ← factsFor imports f.uses
      let assisted := mkApp3 (mkConst ``Function.Assisted) body lib facts
      let solution ← Term.withoutErrToSorry do
        let p ← Term.elabTermEnsuringType term assisted
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars p
      let proof := mkApp5 (mkConst ``Function.close) body lib facts evidence solution
      if let some err := (← Core.getMessageLog).toList.find? (·.severity == .error) then
        throwError "{err.data}"
      checkHoles f.translation.proofs
      if proof.hasSorry || proof.hasMVar then
        throwError "a verification condition is not proved"
      -- Re-evaluate the translation inside the kernel. This conversion
      -- ties the permissions, MIR points and callee table to the exact
      -- code used in the proof, independently of the host evaluator.
      let graph ← install (name ++ `input) (toExpr f.translation)
      let lhs := mkApp (mkConst ``Program.Translation.lower) graph
      let rhs := mkApp3 (mkConst ``Except.ok [0,0]) (mkConst ``String) (mkConst ``Code) (toExpr f.body)
      let decoded := name ++ `lowered
      Language.addChecked (.thmDecl {
        name := decoded, levelParams := [],
        type := ← Meta.mkEq lhs rhs, value := ← Meta.mkEqRefl rhs})
      let d := Declaration.thmDecl {name, levelParams := [], type := goal, value := proof}
      Language.addChecked d
      Alaya.Language.audit [name]
      -- Keep the implementation and its environment behind the declaration.
      -- Later clients receive only the checked contract and its validity.
      let witness := mkApp3 (mkConst ``Function.valid) body lib (mkConst name)
      let publicName := name ++ `valid
      let promise := mkApp (mkConst ``Program.Signature.contract) signature
      let valid ← Meta.mkAppM ``Contract.Valid #[promise]
      Language.addChecked (.thmDecl {name := publicName, levelParams := [], type := valid, value := witness})
      -- Close the same call graph over actual executable bodies. Its
      -- total-correctness proof is a consequence of the modular check.
      let run ← install (name ++ `run) (mkApp3 (mkConst ``Function.run) lib body linked)
      let spec := mkApp2 (mkConst ``Implements) promise run
      let proof := mkApp4 (mkConst ``Function.implements) lib body linked (mkConst name)
      let meets := name ++ `implements
      Language.addChecked (.thmDecl {name := meets, levelParams := [], type := spec, value := proof})
      let fromMIR := mkApp6 (mkConst ``Program.Translation.implements) lib graph body linked
        (mkConst decoded) (mkConst name)
      let mir := name ++ `mir
      Language.addChecked (.thmDecl {
        name := mir, levelParams := [],
        type := ← Meta.inferType fromMIR, value := fromMIR})
      linked ← install (name ++ `linked)
        (mkApp4 (mkConst ``Linked.add) lib linked body (mkConst name))
      Alaya.Language.audit [publicName, meets, mir, decoded]
      providers := providers ++ [mkApp2 (mkConst ``Provider.mk) signature (mkConst publicName)]
      results := results.push (Json.str label)
    catch e =>
      throwError "contract verification failed for {label}\n{e.toMessageData}"
  return Json.mkObj [("ok", true), ("checked", .arr results)]

/-- Install checked contracts in the current namespace using the project's
own interpretation. The file is relative to the importing Lean source. -/
def checkFile (basis : Language.Basis) (file : String) : Command.CommandElabM Unit := do
  let path := ((System.FilePath.mk (← getFileName)).parent.getD ".") / file
  let program ← match Input.decode (← IO.FS.readFile path) with
    | .ok p => pure p
    | .error e => throwError "invalid SVR program: {e}"
  let result ← Command.liftTermElabM (verify basis program)
  IO.println result.compress

elab "#alaya_program " file:str : command =>
  checkFile Language.Standard.profile file.getString

end Svr.Verification
