import Svr.Verification.Check
import Svr.DependencyAudit
import Alaya.BI.Basis

/-! Recheck the borrower without its implementation. The independent
postcondition distinguishes a missing element from a payload of zero by
looking at the original sequence. Only the first payload may change. -/
set_option maxHeartbeats 420000000
set_option maxRecDepth 32000
namespace FirstMutChecks
open Noel Svr.Semantics Svr.Rust Svr.Logic Svr.Logic.Spatial Svr.VC
open Svr.Verification.Assertions
open Alaya.BI (emptyFact sep existsOf)

namespace Clients
run_cmd do
  Svr.Verification.clientsFile Alaya.BI.profile
    "../../../examples/target/alaya/clients/first_mut/example.json"
end Clients

run_cmd do
  Svr.Verification.checkFile Alaya.BI.profile
    "../../../examples/target/alaya/contracts/first_mut/example.json" (some `FirstMutChecks.Clients)

def projection : Resource.Contract := fun _ b =>
  ⟨fun _ _ => Alaya.BI.emp b,
   fun _ s r => emptyFact b (s 0 = r 0 ∧ s 0 = r 1)⟩

theorem generic : Realizes checked.«first_mut::first_mut».image projection :=
  checked.«first_mut::first_mut».spatial

theorem concrete : Realizes checked.«first_mut::first_mut::<u16>».image projection :=
  checked.«first_mut::first_mut::<u16>».spatial

private def element : ScalarType := ⟨⟨2,2⟩,false,.integer⟩

private def nodes {A : Type} (b : BI A) (cell : CellPath → Int → Int → A) (p : Int)
    (xs : List Int) : A :=
  Alaya.Collections.recurse Int (BI A → (Int → Int → A) → (Int → Int → A) → Int → A)
    (fun B _ _ h => emptyFact B (h = 0))
    (fun x _ rest B value link h =>
      sep B (emptyFact B (0 < h)) (sep B (value h x)
        (existsOf B fun q => sep B (link h q) (rest B value link q))))
    xs b (cell (.member 0 element)) (cell (.member 8 (.address true))) p

def change (xs : List Int) : Resource.Contract := fun _ b =>
  ⟨fun cell s => nodes b cell (s 0) xs,
   fun cell s r => sep b (emptyFact b (s 0 = r 1)) (match xs with
     | [] => sep b (emptyFact b (r 0 = 0)) (nodes b cell (s 0) [])
     | x :: tail => sep b (emptyFact b (r 0 = x)) (nodes b cell (s 0) (s 1 :: tail)))⟩

theorem update (xs : List Int) : Realizes checked.«first_mut::update».image (change xs) := by
  cases xs with
  | nil => exact checked.«first_mut::update».spatial []
  | cons x tail => exact checked.«first_mut::update».spatial (x :: tail)

run_meta do
  let book := Lean.Name.num `FirstMutChecks.Clients.AlayaProof 0
  Svr.DependencyAudit.check [``Clients.checked.«first_mut::update».cfg]
    [book ++ `absent, book ++ `present, ``Resource.calling, ``Resource.writing,
      ``Resource.reading, ``Alaya.BI.restore, ``Alaya.BI.ofEq]
    [``checked.«first_mut::first_mut::<u16>».provides]
  Svr.DependencyAudit.check [``update]
    [``Clients.checked.«first_mut::update».cfg, ``checked.«first_mut::first_mut::<u16>».provides,
     ``Executes.call, ``Executes.load, ``Executes.store, ``Svr.Semantics.projectionRoot] []
  Alaya.Language.audit [``update, ``generic, ``concrete]

private def fields (p : Radium.Loc) : Fields :=
  [⟨p,element⟩,⟨p.shift 8,.address true⟩]

private def execute (start : Nat) (n : Int) : Option (Int × List Int) := do
  let image := checked.«first_mut::update».image
  let (a,h) ← Radium.Heap.empty.reserve .heap ⟨16,3⟩
  let (b,h) ← h.reserve .heap ⟨16,3⟩
  let (c,h) ← h.reserve .heap ⟨16,3⟩
  let (z,h) ← h.reserve .heap ⟨16,3⟩
  let (roots,h) ← reserveObjects h image.body.cfg.signature.owners
  let key := Radium.Handle.observe
  let head ← [0,key a,key b,key c][start]?
  let fs := fields a ++ fields b ++ fields c ++ fields z
  let t ← storeFields h (roots ++ fs) [head,42,key b,0,key c,7,0,88,key b]
  let (.returned r,u) := image.runIn 500 t roots (ofFields [head,n]) | none
  guard ((List.range 4).all fun id => u.active id == h.active id)
  let [root,x,l,y,m,w,k,v,s] ← loadFields u (roots ++ fs) | none
  guard (r 1 == head && root == head && [l,m,k,s] == [key b,key c,0,key b])
  return (r 0,[x,y,w,v])

#guard execute 0 9 == some (0,[42,0,7,88])
#guard execute 1 9 == some (42,[9,0,7,88])
#guard execute 2 65535 == some (0,[42,65535,7,88])
#guard execute 3 0 == some (7,[42,0,0,88])

end FirstMutChecks
