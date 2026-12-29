import Alaya.Language.Wire
import Svr.Spec.Predicate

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

structure Certificate where
  identity : String
  imports : List String
  slots : List Json
  result : Json
  plan : Array PlanRow
  deriving BEq

def definitionId (j : Json) : Except String String := do
  let s ← j.getStr?
  unless s.length == 32 && s.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw "invalid rustc definition identity"
  return s

private def planRow (j : Json) : Except String PlanRow := do
  let [b,i,r,cs] ← arr j | throw "invalid plan row"
  return ⟨← b.getNat?, ← i.getNat?, ← r.getNat?, ← many Json.getNat? cs⟩

def Certificate.decode (j : Json) : Except String Certificate := do
  fields j ["identity","imports","slots","public","plan"]
  return ⟨← definitionId (← j.getObjVal? "identity"),
    ← many definitionId (← j.getObjVal? "imports"), ← arr (← j.getObjVal? "slots"),
    ← j.getObjVal? "public", (← many planRow (← j.getObjVal? "plan")).toArray⟩

def Certificate.encode (c : Certificate) : Json :=
  let rows := c.plan.map fun row =>
    Json.arr #[toJson row.block, toJson row.statement, toJson row.rank, toJson row.children]
  Json.mkObj [("identity", .str c.identity), ("imports", toJson c.imports),
    ("slots", toJson c.slots), ("public", c.result), ("plan", .arr rows)]

private def scalar : Scalar → Json
  | .num i => toJson ["int", toString i]
  | .slot n => .arr #["slot", toJson n]
  | .bin op a b =>
    let key := match op with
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
