import Svr.Verification.Check
import Svr.DependencyAudit
import Alaya.BI.Basis

/-! The sequence specification of a right-to-left stateful map. Restate
both recursive predicates independently of the compiled Alaya definitions. -/
namespace ScanChecks
open Noel Svr.Semantics Svr.Rust Svr.Logic.Spatial Svr.VC
open Alaya.BI (emptyFact sep existsOf)
set_option maxHeartbeats 420000000
set_option maxRecDepth 30000

run_cmd do
  Svr.Verification.checkFile Alaya.BI.profile
    "../../../examples/target/alaya/contracts/scan/example.json"

private def incoming {A : Type} (b : BI A) (cell : Int → Int → A) (n i : Int)
    (xs : List Int) : A :=
  Alaya.Collections.recurse Int (BI A → (Int → Int → A) → Int → Int → A)
    (fun B _ _ k => emptyFact B (k = 0))
    (fun x _ rest B slot len k =>
      sep B (emptyFact B (0 < k)) (sep B (emptyFact B (k ≤ len))
        (sep B (slot (k - 1) x) (rest B slot len (k - 1)))))
    xs b cell n i

private def outgoing {A : Type} (b : BI A) (cell : Int → Int → A) (n i : Int)
    (xs : List Int) : A :=
  Alaya.Collections.recurse Int (BI A → (Int → Int → A) → Int → Int → A)
    (fun B _ len k => emptyFact B (k = len))
    (fun x _ rest B slot len k =>
      existsOf B fun j => sep B (emptyFact B (k = j - 1))
        (sep B (slot k x) (rest B slot len j)))
    xs b cell n i

/-- The input slice followed by the seed is exactly the return value
followed by the output slice. The user contract is universal in xs. -/
def specification (xs : List Int) : Resource.Contract := fun _ b =>
  ⟨fun cell s => existsOf b fun (todo : List Int) =>
      sep b (emptyFact b (todo.reverse ++ [s 1] = xs)) (incoming b (cell 0) (s 0) (s 0) todo),
   fun cell s r => existsOf b fun done =>
      sep b (emptyFact b (r 0 :: done = xs)) (outgoing b (cell 0) (s 0) 0 done)⟩

theorem shift (xs : List Int) :
    Svr.Verification.Assertions.Realizes checked.«scan::shift».image (specification xs) :=
  checked.«scan::shift».spatial xs

run_meta do
  let book := Lean.Name.num `ScanChecks.AlayaProof 0
  Svr.DependencyAudit.check [``shift]
    [book ++ `start, book ++ `advance, book ++ `finish, book ++ `rotate,
     ``checked.«scan::map».cfg, ``checked.«scan::shift::{closure#0}».provides,
     ``Resource.induction, ``Resource.writing, ``Resource.reading, ``Resource.calling,
     ``Alaya.BI.restore, ``Alaya.BI.ofEq, ``Executes.store, ``Executes.call] []
  Alaya.Language.audit [``shift]

private def execute (values : List Int) (seed : Int) : Option (Int × List Int) := do
  let ty := RustType.int ⟨2,2⟩ .u16
  let fields := (List.range (values.length+2)).map fun i => (2*i,ty)
  let buffer := RustType.product ⟨2*(values.length+2),2⟩ none fields
  let (xs,h) ← reserveObjects .empty [buffer]
  let t ← storeFields h xs (77 :: values ++ [88])
  let root ← xs[1]?
  let (.returned r,u) := checked.«scan::shift».image.runIn 600 t [root] (ofFields [values.length,seed])
    | none
  return (r 0,← loadFields u xs)

#guard execute [] 6 == some (6,[77,88])
#guard execute [42] 6 == some (42,[77,6,88])
#guard execute [33,0,17,65535] 6 == some (33,[77,0,17,65535,6,88])

end ScanChecks
