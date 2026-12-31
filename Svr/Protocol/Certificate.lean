import Alaya.Language.Wire
import Svr.Spec.Predicate
import Svr.Spec.Correctness
import Svr.Spec.HeapEffect

/-! Public interfaces and row coordinates cross the process boundary.
An input certificate is a proposal for comparison with the reconstructed one. -/
namespace Svr.Protocol
open Lean Svr.Rust Svr.Semantics Svr.Spec Alaya.Language.Codec

structure PlanRow where
  block : Nat
  statement : Nat
  rank : Nat
  children : List Nat
  deriving BEq

def definitionId (j : Json) : Except String String := do
  let s ← j.getStr?
  unless s.length == 32 && s.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw "invalid rustc definition identity"
  return s

/-- A closed call, a slot selected by a function parameter, or an
application of a Rust definition to actual function items. -/
inductive Callee where
  | direct (id : String)
  | formal (parameter : Nat)
  | apply (id : String) (bindings : List (Nat × String))
  deriving BEq, DecidableEq

def Callee.decode (j : Json) : Except String Callee := do
  if let .str _ := j then return .direct (← definitionId j)
  if let .ok n := j.getObjVal? "parameter" then
    fields j ["parameter"]
    return .formal (← n.getNat?)
  fields j ["function","bindings"]
  let args ← (← arr (← j.getObjVal? "bindings")).mapM fun arg => do
    let [n,x] ← arr arg | throw "invalid function operand"
    return (← n.getNat?,← definitionId x)
  if args.isEmpty then throw "empty operation environment"
  return .apply (← definitionId (← j.getObjVal? "function")) args

def Callee.encode : Callee → Json
  | .direct id => .str id
  | .formal n => Json.mkObj [("parameter",toJson n)]
  | .apply id args => Json.mkObj [("function",.str id),("bindings",toJson args)]

def modeJson : Correctness → Json
  | .partial => .str "partial"
  | .total => .str "total"

def correctness (j : Json) (field := "correctness") : Except String Correctness := do
  match ← j.getObjVal? field with
  | .str "partial" => return .partial
  | .str "total" => return .total
  | _ => throw "invalid correctness mode"

def guarantee (j : Json) (mode : Correctness) (effect : HeapEffect := .stable) :=
  let result := j.setObjVal! "correctness" (modeJson mode)
  let result := match effect.history with
    | some n => result.setObjVal! "allocation_bound" (toJson n)
    | none => result
  match effect.rank with
  | 0 => result
  | n+1 => result.setObjVal! "heap_budget" (toJson n)

structure Certificate where
  requested : Correctness
  decreases : Json
  identity : String
  imports : List Callee
  slots : List Json
  result : Json
  plan : Array PlanRow
  deriving BEq

private def planRow (j : Json) : Except String PlanRow := do
  let [b,i,r,cs] ← arr j | throw "invalid plan row"
  return ⟨← b.getNat?, ← i.getNat?, ← r.getNat?, ← many Json.getNat? cs⟩

def Certificate.decode (j : Json) : Except String Certificate := do
  fields j ["requested","decreases","identity","imports","slots","public","plan"]
  return ⟨← correctness j "requested", ← j.getObjVal? "decreases", ← definitionId (← j.getObjVal? "identity"),
    ← many Callee.decode (← j.getObjVal? "imports"), ← arr (← j.getObjVal? "slots"),
    ← j.getObjVal? "public", (← many planRow (← j.getObjVal? "plan")).toArray⟩

def Certificate.encode (c : Certificate) : Json :=
  let rows := c.plan.map fun row =>
    Json.arr #[toJson row.block, toJson row.statement, toJson row.rank, toJson row.children]
  Json.mkObj [("requested", modeJson c.requested), ("decreases", c.decreases),
    ("identity", .str c.identity), ("imports", toJson (c.imports.map Callee.encode)),
    ("slots", toJson c.slots), ("public", c.result), ("plan", .arr rows)]

private def scalar : Scalar → Json
  | .num i => toJson ["int", toString i]
  | .slot n => .arr #["slot", toJson n]
  | .bin op a b =>
    let key := match op with
      | .sameAddress => "same_address"
      | .add => "add" | .sub => "sub" | .mul => "mul" | .lt => "lt"
      | .eq => "eq" | .ne => "ne" | .le => "le" | .and => "and" | .or => "or"
    .arr #[.str key, scalar a, scalar b]

private def inferred : Clause → Except String Json
  | .scalar e => .ok (scalar e)
  | .neg p => do return .arr #["not", ← inferred p]
  | .either p q => do return .arr #["or", ← inferred p, ← inferred q]
  | _ => .error "unsupported inferred relation"

def publicDescription (declared : Json) (post : Option (List Clause)) : Except String Json := do
  let some clauses := post | return declared
  return declared.setObjVal! "ensures" (toJson (← clauses.mapM inferred))

structure VerificationReceipt where
  checked : List String
  evidence : Array Certificate
  candidates : Option (List (String × Json))
  reused : Array String

def VerificationReceipt.encode (r : VerificationReceipt) : Json := Id.run do
  let result := Json.mkObj [("ok", true), ("checked", toJson r.checked),
    ("evidence", .arr (r.evidence.map Certificate.encode))]
  if let some saved := r.candidates then
    return (result.setObjVal! "proofs" (Json.mkObj saved)).setObjVal! "reused" (toJson r.reused)
  return result

end Svr.Protocol
