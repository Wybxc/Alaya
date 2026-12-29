import Svr.VC.Loop
import Svr.VC.Symbolic

/-! The untrusted planner shares rows at equal control and permission
states and peels setup iterations until the loop header is stable. In DFS
postorder an edge to the same or a later row is a back edge. Rank counts
only the acyclic part of a proof. -/
namespace Svr.VC
open Svr.Rust Svr.Semantics Svr.Logic

structure Row where
  site : Site
  info : Inspection
  children : List Nat
  rank : Nat
  loop : Option LoopHint := none

structure Plan where
  rows : Array Row

namespace Plan

/-- Select cuts on MIR block boundaries before inspecting the different
entry storage states. In particular, an overflow pair may be initialized
only after the first iteration. The first common state then occurs at
an assert, which is a poor place for the source-level invariant. -/
private def cuts (cfg : CFG) (path : List Nat) (pc : Nat) :
    Nat → StateM (List Nat × List (Nat × Nat)) Unit
  | 0 => pure ()
  | fuel+1 => do
    if path.contains pc then
      if let some parent := path.head? then
        modify fun (seen,heads) => (seen,(parent,pc) :: heads)
      return
    if (← get).1.contains pc then return
    modify fun (seen,heads) => (pc :: seen,heads)
    let some block := cfg.blocks[pc]? | return
    for j in block.terminator.successors do
      cuts cfg (pc :: path) j fuel

private structure Pending where
  label : Nat
  site : Site
  info : Inspection
  children : List Nat
  needs : List Nat

private abbrev Build := StateT (Array Pending) (Except String)

/-- A shared suffix may use only hypotheses in scope at its new
predecessor. In a nested loop, reaching the inner header from a new
outer iteration is an entry, not an induction step of the inner loop. -/
private def visit (u : Source) (cuts : List (Nat × Nat)) (path : List (Site × Nat))
    (site : Site) : Nat → Build (Nat × List Nat)
  | 0 => throw "cyclic MIR has no stable permission state"
  | fuel+1 => do
    let pc := site.control.pc
    if let some (prev,_) := path.head? then
      if pc.statement == 0 && cuts.contains (prev.control.pc.block,pc.block) then
        if let some (_,id) := path.find? (·.1 == site) then return (id,[id])
    if let some prior := (← get).find? (fun row =>
        row.site == site && row.needs.all fun id => path.any (·.2 == id)) then
      return (prior.label,prior.needs)
    let label := (← get).size + path.length
    let info ← (inspect u site).mapError fun err => s!"{pc}: {err}"
    let mut children := []
    let mut needs := []
    for e in edges info.action do
      let target ← (arrive u.loans info.after e).mapError fun err => s!"{pc}: {err}"
      let (child,deps) ← visit u cuts ((site,label) :: path) target fuel
      needs := (deps ++ needs).eraseDups
      children := children ++ [child]
    needs := needs.erase label
    modify (·.push ⟨label,site,info,children,needs⟩)
    return (label,needs)

open Symbolic

private def branchTest (env : Env) (row : Row) (next : Nat) : Option Scalar := do
  let .switch key [(k,_)] _ := row.info.action | none
  let [hit,miss] := row.children | none
  guard (hit != miss && (k == 0 || k == 1))
  let (expr,_) ← subst env key
  if (next == hit) == (k == 1) then return expr
  match expr with
  | .bin .lt x y => return .bin .le y x
  | .bin .le x y => return .bin .lt y x
  | _ => none

/-- Within the current header's DFS subtree, find one short path back
from each predecessor. Stop at the enclosing loop, so values changed
only outside a nested loop are stable at its header. A diamond is
visited once, even when none of its paths returns to this header. -/
private def paths (rows : Array Row) (header : Nat) : Array (Option Nat) := Id.run do
  let mut incoming : Array (List Nat) := Array.replicate (header+1) []
  for row in rows, i in [:header+1] do
    for j in row.children do
      if j ≤ header then incoming := incoming.modify j (i :: ·)
  let mut next : Array (Option Nat) := Array.replicate (header+1) none
  let mut work := #[header]
  for i in [:header+1] do
    let some k := work[i]? | break
    for j in incoming[k]! do
      if next[j]!.isNone then
        next := next.set! j (some k)
        if j != header then work := work.push j
  return next

/-- A sample proposes a direction. The proof must decrease on *every*
path that reaches the header, including paths not sampled. Claims in
a straight-line header prefix can serve as explicit invariants. -/
private def sample (rows : Array Row) (header : Nat) (next : Array (Option Nat)) :
    Option (Env × List Scalar × List Scalar) := do
  let mut index := header
  let mut env : Env := fun i => some (.slot i,1)
  let mut tests := []
  let mut claims := []
  let mut unconditional := true
  for _ in [:next.size] do
    let row ← rows[index]?
    let some k ← next[index]? | none
    if unconditional then
      for (_,goal) in row.info.steps do
        if let some (expr,_) := goal.bind (subst env) then claims := expr :: claims
    if row.children.length > 1 then unconditional := false
    if let some test := branchTest env row k then tests := test :: tests
    env := update env row.info.action
    if k == header then return (env,tests,claims)
    index := k
  none

/-- A unit step toward a strict bound can reach the bound. A larger
step can pass it by at most the step size minus one. -/
private def limit (fixed : List Nat) (i : Nat) (delta : Int) (test : Scalar) :
    Option (Nat × Scalar) := do
  let .bin op a b := test | none
  guard (op == .lt || op == .le)
  let up := delta > 0
  let (.slot j,bound) := if up then (a,b) else (b,a) | none
  guard (i == j && (reads bound).all fixed.contains)
  let margin := delta + (if op == .le then 0 else if up then -1 else 1)
  let endVal := if margin == 0 then bound else Scalar.bin .add bound (.num margin)
  return (i,if up then .bin .le (.slot i) endVal else .bin .le endVal (.slot i))

private def propose (body : Body) (rows : Array Row) (k : Nat) : Option LoopHint := do
  let header ← rows[k]?
  let next := paths rows k
  let (env,tests,claims) ← sample rows k next
  let init := header.site.control.storage.initialized
  let bounds ← init.mapM fun i => do return (i,← body.fields[i]?)
  let changing := (List.range next.size).flatMap fun j =>
    if next[j]?.join.isSome then (rows[j]?.map (writes ·.info.action)).getD [] else []
  let fixed := init.filter (!changing.contains ·)
  let counters := bounds.filterMap fun (i,t) => do
    let (expr,_) ← env i
    let n ← change i expr
    guard (n != 0)
    let limits := tests.filterMap (limit fixed i n)
    let rank := if n < 0 then Scalar.bin .sub (.slot i) (.num t.lo)
      else .bin .sub (.num t.hi) (.slot i)
    return (rank,limits)
  let (rank,limits) ← counters.find? (!·.2.isEmpty) <|> counters.head?
  return ⟨bounds,fixed,claims,limits,rank⟩

def build (u : Source) : Except String Plan := do
  u.validate
  -- A temporary may be uninitialized at first entry and initialized on
  -- later visits. Only an identical site can discharge a back edge.
  let limit := (u.body.height + 1) * (u.body.cfg.declarations.length + 1)
  let (_,backEdges) := (cuts u.body.cfg [] 0 (u.body.cfg.blocks.length + 1)).run ([],[]) |>.2
  let (_,pending) ← (visit u backEdges [] (entry u.body) limit).run #[]
  let mut indices : Array Nat := Array.replicate pending.size 0
  for row in pending, i in [:pending.size] do indices := indices.set! row.label i
  let mut rows : Array Row := #[]
  let mut headers := []
  for item in pending do
    let mut children := []
    let mut rank := 0
    for child in item.children do
      let some index := indices[child]? | throw "missing successor"
      if let some earlier := rows[index]? then
        rank := max rank earlier.rank
      else if !headers.contains index then
        headers := index :: headers
      children := children ++ [index]
    rows := rows.push ⟨item.site,item.info,children,rank+1,none⟩
  for index in headers do
    let some row := rows[index]? | throw "missing loop header"
    let some hint := propose u.body rows index |
      throw s!"cyclic MIR at {row.site.control.pc} needs a decreasing variant"
    rows := rows.set! index {row with loop := some hint}
  for script in u.proofs do
    unless rows.any (·.site.control.pc == script.point) do
      throw s!"proof! at {script.point} is unreachable in the normal control-flow graph"
  return ⟨rows⟩

end Plan
end Svr.VC
