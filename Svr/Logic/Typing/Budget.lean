import Svr.Semantics.Program

/-! Estimate peak stack usage for declarations in dependency order.
This is a proposal for an acyclic proof, never an execution limit. Every
linked call must prove its callee fits the proposed bound. General
statement and recursion rules take explicit bounds instead. -/
namespace Svr.Semantics

private def demand (table : List (FunctionId × Nat)) : List FunctionId → Nat
  | [] => 0
  | id :: ids =>
    max (((table.find? (·.1 == id)).map Prod.snd).getD 0) (demand table ids)

private def estimates (p : Program) : List (FunctionId × Nat) :=
  p.definitions.foldl (fun table f =>
    (f.id,objectCost f.body.cfg.objects + demand table f.imports) :: table) []

def Image.reserve (i : Image) := demand (estimates i.program) i.entry.imports

def Image.cost (i : Image) := objectCost i.body.cfg.objects + i.reserve

def importsCost : List Image → Nat
  | [] => 0
  | i :: is => max i.cost (importsCost is)

end Svr.Semantics
