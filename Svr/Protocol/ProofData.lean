import Lean

/-! Portable candidates for the proof of a client VC. The format has no
declarations, tactics, code, imports or metavariables. Each entry may only
refer to an earlier node, a generated VC, a layout lemma or a constant in
the fixed kernel environment. Local lemmas expand into the same DAG. -/
namespace Svr.Protocol.ProofData
open Lean

private def maxNodes : Nat := 500000

private def nameParts (n : Name) : Json := .arr <| n.components.toArray.map fun
  | .str _ s => .str s
  | .num _ i => toJson i
  | .anonymous => .null

private def imported (env : Environment) (j : Json) : Except String Name := do
  let parts ← j.getArr?
  if parts.size > 256 then throw "oversized constant name"
  let mut n := Name.anonymous
  for part in parts do
    match part with
    | .str s => n := .str n s
    | _ => n := .num n (← part.getNat?)
  unless (env.getModuleIdxFor? n).isSome do throw s!"unknown library constant {n}"
  return n

private structure Encoder where
  keys : Std.HashMap Expr Nat := {}
  nodes : Array Json := #[]

private abbrev Pack := StateT Encoder (Except String)

private def level (l : Level) : Pack Json := do
  let some u := l.toNat | throw "non-numeric universe"
  if u > 64 then throw "oversized universe"
  return toJson u

private partial def save (env : Environment) (rows : Array Name) (e : Expr) : Pack Nat := do
  if let some n := (← get).keys[e]? then return n
  let child := fun x => do return toJson (← save env rows x)
  let node : Json ← match e with
    | .bvar i => pure <| .arr #["b", toJson i]
    | .const n us => do
      if let some i := rows.findIdx? (· == n) then pure <| .arr #["generated", toJson i]
      else if (env.getModuleIdxFor? n).isSome then
        pure <| .arr #["c", nameParts n, .arr (← us.toArray.mapM level)]
      else
        let some (.thmInfo info) := env.find? n | throw s!"local constant {n}"
        let v := info.value.instantiateLevelParams info.levelParams us
        pure <| .arr #["ref", ← child v]
    | .sort l => do pure <| .arr #["u", ← level l]
    | .app f x => do pure <| .arr #["a", ← child f, ← child x]
    | .lam _ t b _ => do pure <| .arr #["l", ← child t, ← child b]
    | .forallE _ t b _ => do pure <| .arr #["f", ← child t, ← child b]
    | .letE _ t v b _ => do pure <| .arr #["d", ← child t, ← child v, ← child b]
    | .lit (.natVal i) => pure <| .arr #["n", .str (toString i)]
    | .lit (.strVal s) => pure <| .arr #["s", .str s]
    | .proj n i v => do pure <| .arr #["p", nameParts n, toJson i, ← child v]
    | .mdata _ v => do pure <| .arr #["ref", ← child v]
    | .mvar .. | .fvar .. => throw "open proof term"
  let key := (← get).nodes.size
  if key >= maxNodes then throw "oversized proof candidate"
  modify fun s => { keys := s.keys.insert e key, nodes := s.nodes.push node }
  return key

def encode (env : Environment) (rows : Array Name) (e : Expr) : Except String Json := do
  let (_, s) ← (save env rows e).run {}
  return .arr s.nodes

private def readLevel (j : Json) : Except String Level := do
  let u ← j.getNat?
  if u > 64 then throw "oversized universe"
  return Level.ofNat u

def decode (env : Environment) (rows : Array Name) (data : Json) : Except String Expr := do
  let mut terms := #[]
  let nodes ← data.getArr?
  if nodes.size > maxNodes then throw "oversized proof candidate"
  for node in nodes do
    let child := fun (j : Json) => do
      let some e := terms[← j.getNat?]? | throw "invalid proof edge"
      pure e
    let e : Expr ← match ← node.getArr? with
      | #[.str "b", i] => do
        let index ← i.getNat?
        if index >= nodes.size then throw "invalid bound variable"
        pure <| mkBVar index
      | #[.str "c", n, .arr us] => do
        if us.size > 256 then throw "oversized universe list"
        pure <| mkConst (← imported env n) (← us.toList.mapM readLevel)
      | #[.str "generated", i] => do
        let some n := rows[← i.getNat?]? | throw "invalid generated declaration index"
        pure <| mkConst n
      | #[.str "u", l] => do pure <| mkSort (← readLevel l)
      | #[.str "a", f, a] => do pure <| mkApp (← child f) (← child a)
      | #[.str "l", t, b] => do pure <| mkLambda `x .default (← child t) (← child b)
      | #[.str "f", t, b] => do pure <| mkForall `x .default (← child t) (← child b)
      | #[.str "d", t, v, b] => do pure <| mkLet `x (← child t) (← child v) (← child b)
      | #[.str "n", .str s] => do
        let some n := s.toNat? | throw "invalid natural literal"
        pure (mkRawNatLit n)
      | #[.str "s", .str s] => pure <| mkStrLit s
      | #[.str "p", n, i, v] => do
        let index ← i.getNat?
        if index >= maxNodes then throw "oversized projection"
        pure <| mkProj (← imported env n) index (← child v)
      | #[.str "ref", v] => child v
      | _ => throw "invalid proof node"
    terms := terms.push e
  let some root := terms.back? | throw "missing candidate"
  if root.hasLooseBVars || root.hasSorry then throw "incomplete candidate"
  return root

end Svr.Protocol.ProofData
