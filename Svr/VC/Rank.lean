import Svr.VC.Plan

/-! Suggestions for the entry ranks of a recursive component. Inspect one
incoming environment at each call site. These samples can only suggest a
measure. The checker proves the bound at every entry and the strict decrease
at every reachable recursive call, including paths omitted by sampling. -/
namespace Svr.VC.Rank
open Svr.Rust Svr.Semantics Symbolic

/-- Import slots contain component indices for internal calls only. -/
structure Member where
  source : Source
  peers : List (Option Nat)

private structure Edge where
  caller : Nat
  callee : Nat
  actual : List (Option Scalar)

private def samples (m : Member) (caller : Nat) : List Edge := Id.run do
  let .ok (rows,_) := Plan.graph m.source | return []
  if rows.isEmpty then return []
  let order := m.source.body.cfg.signature.order
  let init : Env := fun i => order[i]?.map (fun j => (Scalar.slot j,1))
  let mut envs : Array (Option Env) := Array.replicate rows.size none
  envs := envs.set! (rows.size-1) (some init)
  let mut edges := []
  for k in [:rows.size] do
    let i := rows.size - 1 - k
    let some row := rows[i]? | continue
    let some env := envs[i]?.join | continue
    if let .call slot args _ := row.info.action then
      if let some j := m.peers[slot]?.join then
        let actual := args.map fun a => (subst env a).map Prod.fst
        edges := Edge.mk caller j actual :: edges
    for j in row.children do
      if j < i && envs[j]?.join.isNone then
        envs := envs.set! j (some (update env row.info.action))
  return edges

private def shift (i : Nat) (e : Edge) : Option Int := do
  change i (← e.actual[i]?.join)

/-- On edges that preserve the main counter the phase must strictly
decrease. The longest path to a sink is the least such phase. A cycle of
ties leaves no phase assignment, so skip this guess. -/
private def phased (n : Nat) (ties : List Edge) (rank : Scalar) : Option (List Scalar) := do
  if ties.isEmpty then return List.replicate n rank
  let mut phase := Array.replicate n 0
  for _ in [:n] do
    let mut next := phase
    for e in ties do
      next := next.set! e.caller (max next[e.caller]! (phase[e.callee]!+1))
    if phase == next then
      let scale := phase.foldl max 0 + 1
      return phase.toList.map fun k => .bin .add (.bin .mul (.num scale) rank) (.num k)
    phase := next
  none

/-- Use a shared field or a difference of fields. If a second counter
decreases when the first stays put, pack the pair in mathematical integers
using the second field's range. Its reset is unrestricted at a strict step
of the first counter. -/
private def guesses (n : Nat) (types : List ScalarType) (edges : List Edge) :
    List (List Scalar) := Id.run do
  let mut out := []
  for (t,i) in types.zipIdx do
    let deltas := edges.filterMap (shift i)
    if !deltas.any (· != 0) then continue
    let ties := edges.filter (fun e => shift i e == some 0)
    if deltas.all (· ≤ 0) then
      let low := Scalar.bin .sub (.slot i) (.num t.lo)
      for rank in (if t.lo == 0 then [Scalar.slot i] else [.slot i,low]) do
        if let some r := phased n ties rank then out := r :: out
      if !ties.isEmpty then
        for (u,j) in types.zipIdx do
          let changes := ties.filterMap (shift j)
          if i == j || changes.isEmpty || !changes.all (· < 0) then continue
          let high := Scalar.bin .mul (.num (u.hi-u.lo+1)) low
          let r := Scalar.bin .add high (.bin .sub (.slot j) (.num u.lo))
          out := List.replicate n r :: out
    if deltas.all (· ≥ 0) then
      for limit in (if t.signed then [0,t.hi] else [t.hi]) do
        if let some r := phased n ties (.bin .sub (.num limit) (.slot i)) then out := r :: out
    for j in [:types.length] do
      if i == j then continue
      let diff := fun e => (shift i e).bind fun a => (shift j e).map fun b => a - b
      let changes := edges.filterMap diff
      if !changes.any (· != 0) then continue
      let stalled := edges.filter (fun e => diff e == some 0)
      let (a,b) := if changes.all (· ≥ 0) then (j,i) else (i,j)
      if changes.any (· < 0) && changes.any (· > 0) then continue
      if let some r := phased n stalled (.bin .sub (.slot a) (.slot b)) then out := r :: out
  return out.reverse

def propose (group : List Member) : List (List Scalar) :=
  let inputs := group.map (·.source.body.cfg.signature.inputs)
  let width := inputs.foldl (fun w ts => max w ts.length) 1
  let fields := (List.range width).map fun i => inputs.map fun ts =>
    if ts.isEmpty then Scalar.num 0 else .slot (if i < ts.length then i else 0)
  let edges := group.zipIdx.flatMap fun (m,i) => samples m i
  let common := (inputs.headD []).take (inputs.foldl (fun w ts => min w ts.length) width)
  -- Keep all projections as a fallback even when the sampled path loses
  -- a value or reaches a call ruled out by a precondition.
  (guesses group.length common edges ++ fields).eraseDups

end Svr.VC.Rank
