import Alaya.Program.Run
import Alaya.Language.Wire

/-! Closed MIR programs are data, never Lean source. The only generated
declarations are proofs of the fixed denotation from Program.Pure. -/
namespace Alaya.Program.Pure
open Lean Lean.Elab Alaya.Language.Codec

namespace Input

private def number (j : Json) : Except String Int := do
  let some n := (← j.getStr?).toInt? | throw "expected decimal integer"
  return n

private def bounds (j : Json) : Except String Range := do
  let [l, h] ← arr j | throw "expected scalar range"
  let lo ← number l
  let hi ← number h
  unless lo ≤ hi do throw "empty scalar range"
  return ⟨lo, hi⟩

private def op : String → Except String Op
  | "add" => .ok .add
  | "sub" => .ok .sub
  | "mul" => .ok .mul
  | "eq" => .ok .eq
  | "ne" => .ok .ne
  | "lt" => .ok .lt
  | "le" => .ok .le
  | "and" => .ok .and
  | "or" => .ok .or
  | key => .error s!"unknown scalar operation {key}"

private def expression (limit : Nat) : Nat → Json → Except String Expr
  | 0, _ => throw "expression too deep"
  | fuel+1, j => do
    match ← arr j with
    | [.str "int", n] => return .num (← number n)
    | [.str "slot", k] =>
      let i ← k.getNat?
      unless i < limit do throw s!"invalid operand {i}"
      return .slot i
    | [.str key, a, b] =>
      return .bin (← op key) (← expression limit fuel a) (← expression limit fuel b)
    | _ => throw "invalid scalar expression"

private structure Frame where
  result : Nat
  slots : List Range
  library : List Signature

private def code (ctx : Frame) : Nat → Json → Except String Code
  | 0, _ => throw "program too deep"
  | fuel+1, j => do
    let e := expression ctx.slots.length 128
    let next := code ctx fuel
    match ← arr j with
    | [.str "return"] => return .ret ctx.result
    | [.str "unreachable"] => return .fail
    | [.str "assign", k, list, tail] =>
      let base ← k.getNat?
      let xs ← many e list
      unless base + xs.length ≤ ctx.slots.length do throw "invalid assignment destination"
      return .assign base ((ctx.slots.drop base).take xs.length) xs (← next tail)
    | [.str "assert", p, tail] => return .guard (← e p) (← next tail)
    | [.str "branch", p, yes, no] => return .branch (← e p) (← next yes) (← next no)
    | [.str "call", idx, list, k, tail] =>
      let target ← idx.getNat?
      let some sig := ctx.library[target]? | throw "unknown, recursive or forward call"
      let base ← k.getNat?
      let args ← many e list
      unless args.length == sig.inputs.length &&
          ((ctx.slots.drop base).take sig.outputs.length) == sig.outputs do
        throw "incompatible call signature"
      return .call target args base sig.outputs.length (← next tail)
    | _ => throw "invalid program instruction"

def decode (data : String) : Except String (List (String × Function)) := do
  let j ← Json.parse data
  fields j ["format","functions"]
  unless (← j.getObjVal? "format") == .str "alaya/pure/1" do throw "wrong program version"
  let mut seen : List (String × Function) := []
  for f in ← arr (← j.getObjVal? "functions") do
    fields f ["name","inputs","outputs","locals","requires","ensures","body"]
    let name ← (← f.getObjVal? "name").getStr?
    if name.isEmpty || seen.any (·.1 == name) then throw "invalid or duplicate function"
    let inputs ← many bounds (← f.getObjVal? "inputs")
    let outputs ← many bounds (← f.getObjVal? "outputs")
    let locals ← many bounds (← f.getObjVal? "locals")
    let pre ← many (expression inputs.length 128) (← f.getObjVal? "requires")
    let post ← many (expression (inputs.length + outputs.length) 128) (← f.getObjVal? "ensures")
    if post.isEmpty then throw s!"{name} needs a postcondition"
    let frame : Frame := ⟨inputs.length, inputs ++ outputs ++ locals, seen.map (·.2.signature)⟩
    let body ← code frame 1024 (← f.getObjVal? "body")
    seen := seen ++ [(name, ⟨⟨inputs, outputs, pre, post⟩, body⟩)]
  if seen.isEmpty then throw "empty program"
  return seen

end Input

private def install (name : Name) (value : Lean.Expr) : Term.TermElabM Lean.Expr := do
  let type ← Meta.inferType value
  addDecl (.defnDecl {name, levelParams := [], type, value, hints := .abbrev, safety := .safe})
  return mkConst name

/-- The solver can only propose a term of the already constructed goal.
Each previous declaration must pass both the kernel and axiom audit before
its contract can be used in this environment. -/
private def verify (fs : List (String × Function)) : Term.TermElabM Json := do
  let mut providers := []
  let mut linked := mkConst ``Linked.empty
  let mut results := #[]
  for (label, f) in fs do
    let lib ← Meta.mkListLit (mkConst ``Provider) providers
    let body := toExpr f
    let goal := mkApp2 (mkConst ``Function.Correct) body lib
    -- The label is a single component beneath our namespace. No lookup
    -- of an existing Lean declaration is performed with a supplied name.
    let name := Name.str ((← getCurrNamespace) ++ `checked) label
    let term ← `(by
      unfold Function.Correct Checks
      intro s h
      simp [Signature.contract, Code.denote, Expr.eval, Op.apply,
        holds, fits, bit, update, values, Contract.call, wp_branch, wp_establish,
        wp_return, wp_fail, wp_call] at h ⊢
      <;> (repeat' first | apply And.intro | intro) <;> omega)
    try
      let proof ← Term.withoutErrToSorry do
        let p ← Term.elabTermEnsuringType term goal
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars p
      if proof.hasSorry || proof.hasMVar then
        throwError "a verification condition is not proved"
      let d := Declaration.thmDecl {name, levelParams := [], type := goal, value := proof}
      if let .error _ := (← getEnv).toKernelEnv.addDecl (← getOptions) d then
        throwError "kernel rejected the contract proof"
      addDecl d
      Alaya.Language.audit [name]
      -- Keep the implementation and its environment behind the declaration.
      -- Later clients receive only the checked contract and its validity.
      let witness := mkApp3 (mkConst ``Function.valid) body lib (mkConst name)
      let publicName := name ++ `valid
      let promise := mkApp (mkConst ``Signature.contract) (toExpr f.signature)
      let valid ← Meta.mkAppM ``Contract.Valid #[promise]
      addDecl (.thmDecl {name := publicName, levelParams := [], type := valid, value := witness})
      -- Close the same call graph over actual executable bodies. Its
      -- total-correctness proof is a consequence of the modular check.
      let run ← install (name ++ `run) (mkApp3 (mkConst ``Function.run) lib body linked)
      let spec := mkApp2 (mkConst ``Implements) promise run
      let proof := mkApp4 (mkConst ``Function.implements) lib body linked (mkConst name)
      let meets := name ++ `implements
      addDecl (.thmDecl {name := meets, levelParams := [], type := spec, value := proof})
      linked ← install (name ++ `linked)
        (mkApp4 (mkConst ``Linked.add) lib linked body (mkConst name))
      Alaya.Language.audit [publicName, meets]
      providers := providers ++ [mkApp2 (mkConst ``Provider.mk) (toExpr f.signature) (mkConst publicName)]
      results := results.push (Json.str label)
    catch e =>
      throwError "contract verification failed for {label}\n{e.toMessageData}"
  return Json.mkObj [("ok", true), ("checked", .arr results)]

elab "#alaya_program " file:str : command => do
  let path := ((System.FilePath.mk (← getFileName)).parent.getD ".") / file.getString
  let program ← match Input.decode (← IO.FS.readFile path) with
    | .ok p => pure p
    | .error e => throwError "invalid Alaya program: {e}"
  let result ← Command.liftTermElabM (verify program)
  IO.println result.compress

end Alaya.Program.Pure
