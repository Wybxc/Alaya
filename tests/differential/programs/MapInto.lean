import Svr.Verification.Check
import Svr.DependencyAudit
import Alaya.BI.Basis

/-! Reconstruct the relation between two different widths and the final
closure state. The source cells reappear verbatim in the output. -/
namespace MapIntoChecks
open Noel Svr.Semantics Svr.Rust Svr.Logic.Spatial Svr.VC
open Alaya.BI (emptyFact sep existsOf)
set_option maxHeartbeats 480000000
set_option maxRecDepth 32000

namespace Clients
run_cmd do
  Svr.Verification.clientsFile Alaya.BI.profile
    "../../../examples/target/alaya/clients/map_into/example.json"
end Clients

run_cmd do
  Svr.Verification.checkFile Alaya.BI.profile
    "../../../examples/target/alaya/contracts/map_into/example.json" (some `MapIntoChecks.Clients)

private abbrev Cells (A : Type) := Int → Int → A

private def pending {A : Type} (b : BI A) (src dst : Cells A) (n m i carry last : Int)
    (xs : List Int) : A :=
  Alaya.Collections.recurse Int (BI A → Cells A → Cells A → Int → Int → Int → Int → Int → A)
    (fun B _ _ len _ k prev z => sep B (emptyFact B (k = len)) (emptyFact B (prev = z)))
    (fun x _ rest B s d len cap k _ z => existsOf B fun old =>
      sep B (emptyFact B (k < len)) (sep B (emptyFact B (k < cap))
        (sep B (s k x) (sep B (d k old) (rest B s d len cap (k+1) x z)))))
    xs b src dst n m i carry last

private def mapped {A : Type} (b : BI A) (src dst : Cells A) (n i carry : Int)
    (xs : List Int) : A :=
  Alaya.Collections.recurse Int (BI A → Cells A → Cells A → Int → Int → Int → A)
    (fun B _ _ len k _ => emptyFact B (k = len))
    (fun x _ rest B s d len k prev =>
      sep B (s k x) (sep B (d k prev) (rest B s d len (k+1) x)))
    xs b src dst n i carry

def specification (last : Int) (xs : List Int) : Resource.Contract := fun _ b =>
  ⟨fun cell s => sep b (emptyFact b (s 2 = s 2))
      (pending b (cell 0) (cell 1) (s 0) (s 1) 0 (s 2) last xs),
   fun cell s r => sep b (emptyFact b (r 0 = last))
      (mapped b (cell 0) (cell 1) (s 0) 0 (s 2) xs)⟩

theorem shift (last : Int) (xs : List Int) :
    Svr.Verification.Assertions.Realizes checked.«map_into::shift».image (specification last xs) :=
  checked.«map_into::shift».spatial last xs

run_meta do
  let book := Lean.Name.num `MapIntoChecks.Clients.AlayaProof 0
  Svr.DependencyAudit.check [``Clients.checked.«map_into::map».cfg]
    [book ++ `start, book ++ `step, book ++ `finish, book ++ `prepend,
     ``Resource.induction, ``Resource.writing, ``Resource.reading, ``Resource.calling,
     ``Alaya.BI.restore] [``checked.«map_into::shift::{closure#0}».provides]
  Svr.DependencyAudit.check [``shift] [``Clients.checked.«map_into::map».cfg,
    ``checked.«map_into::shift::{closure#0}».provides, ``Executes.store, ``Executes.call] []
  Alaya.Language.audit [``shift]

private def execute (values : List Int) (seed : Int) : Option (Int × List Int × List Int) := do
  let n := values.length
  let src := RustType.int ⟨2,2⟩ .u16
  let dst := RustType.int ⟨4,4⟩ .u32
  let (xs,h) ← reserveObjects .empty [RustType.product ⟨2*(n+2),2⟩ none
      ((List.range (n+2)).map fun i => (2*i,src))]
  let (ys,h) ← reserveObjects h [RustType.product ⟨4*(n+3),4⟩ none
      ((List.range (n+3)).map fun i => (4*i,dst))]
  let t ← storeFields h xs (77 :: values ++ [88])
  let t ← storeFields t ys (99 :: List.replicate n 101 ++ [102,103])
  let a ← xs[1]?
  let b ← ys[1]?
  let (.returned r,u) := checked.«map_into::shift».image.runIn 800 t [a,b] (ofFields [n,n+1,seed])
    | none
  return (r 0,← loadFields u xs,← loadFields u ys)

#guard execute [] 6 == some (6,[77,88],[99,102,103])
#guard execute [42] 6 == some (42,[77,42,88],[99,6,102,103])
#guard execute [33,0,65535] 4294967295 ==
  some (65535,[77,33,0,65535,88],[99,4294967295,33,0,102,103])

end MapIntoChecks
