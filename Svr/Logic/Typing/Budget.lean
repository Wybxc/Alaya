import Svr.Semantics.Program

/-! Estimate peak stack usage. A forward edge within a recursive
component reserves a bounded number of frames plus the largest preceding
provider. The linker proves the actual decrease, frame size and capacity
checks in either mode. The physical call step never consults this hint. -/
namespace Svr.Semantics

private def demand (table : List (FunctionId × Nat)) : List FunctionId → Nat
  | [] => 0
  | id :: ids =>
    max (((table.find? (·.1 == id)).map Prod.snd).getD 0) (demand table ids)

/-- The automatic rank proposal supports the full range of a 32-bit
counter. Larger inputs need an appropriate bound in the precondition.
Manual spatial proofs can choose arbitrary input-dependent budgets. -/
def rankCapacity : Nat := 2^32

private def estimates (p : Program) : List (FunctionId × Nat) :=
  let largest := p.definitions.foldl (fun n f => max n (objectCost f.body.cfg.objects)) 0
  p.definitions.foldl (fun table f =>
    let reserve := if f.imports.all (fun id => table.any (·.1 == id)) then
        demand table f.imports
      else
        rankCapacity * largest + table.foldl (fun n e => max n e.2) 0
    (f.id,objectCost f.body.cfg.objects + reserve) :: table) []

/-- Use the entry's own estimate. Looking up its imports a second time
would count a self-call's frame twice and invalidate ordinary callers. -/
def Image.reserve (i : Image) :=
  let table := estimates i.program
  match table.find? (·.1 == i.id) with
  | some (_,total) => total - objectCost i.body.cfg.objects
  | none => demand table i.entry.imports

def Image.cost (i : Image) := objectCost i.body.cfg.objects + i.reserve

def importsCost : List Image → Nat
  | [] => 0
  | i :: is => max i.cost (importsCost is)

end Svr.Semantics
