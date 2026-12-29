import Transforms.Compose.Goals

namespace Transforms.Compose
open Lean Alaya.Proof

def decode (j : Json) : Except String Receipt := do
  let [.str "svr/compose/1", deps, body, slot, value, mid, result, n, m] := (← j.getArr?).toList
    | throw "expected versioned two-stage evidence"
  let rules ← (← deps.getArr?).toList.mapM Json.getStr?
  let request : Substitution.Request :=
    ⟨← Replay.decodeTree body, ← slot.getNat?, ← Replay.decodeTree value⟩
  return ⟨rules, request, ← Replay.decodeTree mid, ← Replay.decodeTree result,
    ← n.getNat?, ← m.getNat?⟩

def diagnose (c : Claim) (r : Receipt) : Except String Unit := do
  unless permitted c r do throw "permission: expected two fixed dependencies and a closed problem"
  unless Substitution.fits r.request do throw "representation: invalid replacement, input or index"
  unless c.target == r.target do throw "reification: exact binding or result differs"
  match r.first with
  | .error _ => throw "substitution: exhausted or invalid move"
  | .ok x => unless x == r.intermediate do throw "substitution: wrong intermediate"
  match r.second with
  | .error _ => throw "simplification: exhausted or invalid move"
  | .ok y => unless y == r.output do throw "simplification: wrong result"

/-- Recheck using just proof terms. No value computed by the diagnostic
pass enters the proof. The kernel reduces both programs and verifies
the syntax link as well as the original Alaya proposition. -/
def kernel (c : Claim) (r : Receipt) (name : Name) :
    MetaM (Except String (Declaration × Lean.Environment)) := do
  let goal := toExpr c
  let data := toExpr r
  let exactInput ← Meta.mkEqRefl (toExpr c.target)
  let ok ← Meta.mkEqRefl (mkConst ``Bool.true)
  let first ← Meta.mkEqRefl (mkApp (mkConst ``Receipt.first) data)
  let second ← Meta.mkEqRefl (mkApp (mkConst ``Receipt.second) data)
  let result := mkAppN (mkConst ``Substitution.use_both)
    #[mkConst subName, mkConst Replay.theoremName, toExpr r.request,
      toExpr r.intermediate, toExpr r.output, toExpr r.firstDepth, toExpr r.secondDepth,
      ok, first, second]
  let type := mkApp2 (mkConst ``Verified) goal data
  let value := mkAppN (mkConst ``Verified.mk) #[goal, data, ok, exactInput, ok, first, second, result]
  let d := Declaration.thmDecl {name, levelParams := [], type, value}
  let .ok ready := checkedExtension (← getEnv) (← getOptions) d |
    return .error "kernel: invalid binding, execution or claim"
  return .ok (d, ready)

def install (c : Claim) (r : Receipt) (name : Name) : MetaM Json := do
  for n in [subName, Replay.theoremName] do
    unless (← getEnv).contains n do throwError "dependency: missing {n}"
  if let .error e := diagnose c r then throwError "{e}"
  let result ← kernel c r name
  let .ok (d, ready) := result | throwError "kernel: invalid binding, execution or claim"
  let .thmDecl t := d | throwError "expected a theorem"
  for n in [subName, Replay.theoremName] do
    unless t.value.getUsedConstants.contains n do throwError "dependency: bypassed {n}"
  setEnv ready
  Alaya.Language.audit [name]
  let deps ← collectAxioms name
  return Json.mkObj [("ok", true), ("name", c.name), ("dependencies", toJson allowed),
    ("axioms", toJson (deps.toList.map Name.toString))]

end Transforms.Compose
