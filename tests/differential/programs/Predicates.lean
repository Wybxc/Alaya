import Svr.Verification.Check
import Svr.DependencyAudit
import Alaya.BI.Basis

/-! Replay a linked list proof. Reconstruct its whole public contract without
using any of the emitted mathematical definitions. Exercise the rustc image
on a proper subview of a physical allocation, including untouched cells. -/
set_option maxHeartbeats 300000000
set_option maxRecDepth 24000

namespace PredicateChecks
open Noel Svr.Semantics Svr.Rust Svr.Logic.Spatial Svr.VC
open scoped Noel.Logic

run_cmd do
  Svr.Verification.checkFile Alaya.BI.profile
    "../../../examples/target/alaya/contracts/reverse/example.json"

def nodes {A : Type} (b : BI A) (atIndex : Int → Int → A) (n h : Int) (xs : List Int) : A :=
  Alaya.Collections.recurse Int (BI A → (Int → Int → A) → Int → Int → A)
    (fun B _ _ p => Alaya.BI.emptyFact B (p = 0))
    (fun i _ rest B link len p =>
      Alaya.BI.sep B (Alaya.BI.emptyFact B (p = i))
        (Alaya.BI.sep B (Alaya.BI.emptyFact B (0 < p))
          (Alaya.BI.sep B (Alaya.BI.emptyFact B (p < len))
            (Alaya.BI.existsOf B fun q => Alaya.BI.sep B (link p q) (rest B link len q)))))
    xs b atIndex n h

def reverseSpec (xs : List Int) : Resource.Contract :=
  fun _ b =>
    ⟨fun cell seed => nodes b (cell 0) (seed 0) (seed 1) xs,
     fun cell seed out => nodes b (cell 0) (seed 0) (out 0) xs.reverse⟩

theorem reverse (xs : List Int) :
    Svr.Verification.Assertions.Realizes checked.«reverse::reverse».image (reverseSpec xs) :=
  checked.«reverse::reverse».spatial xs

run_meta do
  let book := Lean.Name.num `PredicateChecks.AlayaProof 0
  Svr.DependencyAudit.check [``reverse]
    [book ++ `start, book ++ `advance, book ++ `finish, book ++ `move_front, book ++ `regroup,
     ``Resource.certify, ``Resource.Proves.row, ``Resource.induction, ``Resource.reading,
     ``Resource.writing, ``Executes.load, ``Executes.store, ``Indexed.writeChange,
     ``Conditions.Checked.tracedSpec, ``Alaya.Proof.Catalog.listInduction] []
  Alaya.Language.audit [``reverse]

private def finish : Nat → Machine → Option (Output × Radium.Heap)
  | 0, _ => none
  | fuel+1, m => do
    if let .returning r [] := m.config then return (r,m.heap)
    let (_,next) ← step m
    finish fuel next

private def execute (head : Int) (links : List Int) : Option (Int × List Int) := do
  let cell := RustType.int ⟨8,8⟩ .usize
  let fields := (List.range (links.length+2)).map fun i => (8*i,cell)
  let buffer := RustType.product ⟨8*(links.length+2),8⟩ none fields
  let (xs,h) ← reserveObjects .empty [buffer]
  let t ← storeFields h xs (77 :: links ++ [88])
  let root ← xs[1]?
  let m ← start checked.«reverse::reverse».image t [root] (ofFields [links.length,head])
  let (r,u) ← finish 400 m
  return (r.observation 0,← loadFields u xs)

#guard execute 0 [60,7] == some (0,[77,60,7,88])
#guard execute 1 [60,0] == some (1,[77,60,0,88])
-- 2 → 4 → 1 → 0. Entries 0, 3 and both ends of the buffer remain unchanged.
#guard execute 2 [60,0,4,50,1] == some (1,[77,60,4,0,50,2,88])
#guard execute 2 [60,0] == none
-- A cycle violates the separating precondition. Execution alone is
-- possible, and does not check the logic on behalf of the caller.
#guard execute 2 [60,0,2] == some (2,[77,60,0,2,88])

end PredicateChecks
