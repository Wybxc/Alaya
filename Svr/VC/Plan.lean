import Svr.VC.Rules

/-! The planner is untrusted. Each edge is an index into the already built
prefix. A row is keyed by a program point and the complete borrow state.
The truth of its annotation is established later by ValidPlan.row. -/
namespace Svr.VC
open Svr.Rust Svr.Semantics

structure Row where
  site : Site
  info : Inspection
  children : List Nat
  rank : Nat

structure Plan where
  rows : Array Row

namespace Plan

private def insert (rows : Array Row) (s : Site) (i : Inspection) (children : List Nat) :
    Array Row :=
  let rank := children.foldl (fun n k => max n ((rows[k]?.map Row.rank).getD 0)) 0
  rows.push ⟨s, i, children, rank + 1⟩

private abbrev Build := StateT (Array Row) (Except String)

/-- Fuel bounds the length of a simple path in the source graph, not
the number of possible paths through a diamond. Check the active path
before consulting the memo table to reject all reachable back edges. -/
private def visit (u : Source) : Nat → List Point → Site → Build Nat
  | 0, _, _ => throw "cyclic MIR"
  | fuel+1, path, site => do
    let pc := site.control.pc
    if path.contains pc then throw s!"cyclic MIR at {pc}"
    if let some k := (← get).findIdx? (·.site == site) then return k
    let info ← (inspect u site).mapError fun err => s!"{pc}: {err}"
    let mut children := []
    for e in edges info.action do
      let target ← (arrive u.body u.loans info.after e).mapError fun err => s!"{pc}: {err}"
      children := children ++ [← visit u fuel (pc :: path) target]
    let rows ← get
    set (insert rows site info children)
    return rows.size

def build (u : Source) : Except String Plan := do
  u.validate
  let height := u.body.cfg.blocks.foldl (fun n b => n + b.statements.length + 1) 0
  let (_, rows) ← (visit u height [] (entry u.body)).run #[]
  for script in u.proofs do
    unless rows.any (·.site.control.pc == script.point) do
      throw s!"proof! at {script.point} is unreachable in the normal control-flow graph"
  return ⟨rows⟩

end Plan
end Svr.VC
