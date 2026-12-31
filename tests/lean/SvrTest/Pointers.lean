import Svr.Semantics
import Svr.Logic.Memory.Pointer
import Svr.VC.Plan
import Alaya.Language.Audit

namespace SvrTest.Pointers
open Svr.Rust Svr.Semantics

private def byte : RustType := .int ⟨1,1⟩ .u8
private def pair : RustType := .product ⟨2,1⟩ none [(0,byte),(1,byte)]
private def refTo (t : RustType) : RustType := .pointer ⟨8,8⟩ .exclusive t
private def node : RustType := .product ⟨16,8⟩ (some "Node") [(0,byte),(8,refTo pair)]

#guard node.valid && !node.observable

-- The slot, the pointer in the slot and the projected field are distinct
-- places. A second allocation at the same address must not revive a pointer.
private def indirect : Option Int := do
  let (p,h) ← Radium.Heap.empty.reserve .heap node.layout.physical
  let (q,h) ← h.allocate .heap pair.layout.physical [.plain 5,.plain 17]
  let root : Address := ⟨p,node⟩
  let target : Address := ⟨q,pair⟩
  let slot ← root.field 1
  guard (slot.deref h).isNone
  guard (slot.storePointer h ⟨q,byte⟩).isNone
  let h ← slot.storePointer h target
  let field ← root.project h [.field 1,.deref,.field 1]
  guard (field.loc == q.shift 1)
  let endPtr ← target.offset h 1
  guard (endPtr.loc == q.shift 2 && (endPtr.offset h 1).isNone)
  guard (slot.storePointer h endPtr).isNone
  let start ← endPtr.offset h (-1)
  guard (start.loc == q && (start.offset h (-1)).isNone)
  let torn ← h.write (slot.loc.shift 4) ⟨1,0⟩ .sc [.plain 0]
  guard (slot.deref torn).isNone
  let freed ← h.free .heap q pair.layout.physical
  let (q',fresh) ← freed.reserve .heap pair.layout.physical
  guard (q.addr == q'.addr && q.provenance != q'.provenance)
  guard ((slot.deref fresh).isNone && (target.offset fresh 0).isNone)
  (← field.fields.head?).load h

#guard indirect == some 17

private def image := Image.root ⟨"writeThenRead",
  ⟨⟨⟨[refTo byte],byte,false⟩,[],[⟨[
    .assign (.indirect 1) [.num 71],
    .assign (.direct 0) [.read (.copy (.indirect 1))]],.ret⟩]⟩,[]⟩,[]⟩

-- Keep the CFG, control state, frame and heap identical. Replace only
-- the register. An unchecked machine follows the new pointer on both
-- steps even though its nominal binding still selects the old location.
private def execute (change : Radium.Value → Radium.Loc → Radium.Value) : Option (List Int) := do
  let m ← image.launch (ofFields [4])
  let .running i c f [(_,original)] k := m.config | none
  let (q,h) ← m.heap.allocate .heap ⟨1,0⟩ [.plain 23]
  let (_,next) ← step ⟨.running i c f [(1,change original q)] k,h⟩
  let (_,done) ← step next
  loadFields done.heap (f.fields ++ (Address.mk q byte).fields)

#guard execute (fun v _ => v) == some [71,71,23]
#guard execute (fun _ q => Radium.pointerBytes q) == some [4,71,71]
#guard execute (fun v _ => v.set 2 .poison) == none
#guard execute (fun _ q => Radium.pointerBytes (q.shift 1)) == none
#guard execute (fun _ q => Radium.pointerBytes {q with provenance := .alloc 99}) == none
#guard (Address.ofPointer (refTo byte) (Radium.pointerBytes ⟨.alloc 0,3⟩)).isNone

private def projectLeft : Body :=
  ⟨⟨⟨[refTo pair],refTo byte,false⟩,[],[⟨[.borrow 0 ((Place.indirect 1).field 0)],.ret⟩]⟩,[]⟩

private def caller := Image.root ⟨"caller",
  ⟨⟨⟨[refTo pair],byte,false⟩,[refTo byte],[
     ⟨[],.call 0 [.loan 1 false] (.reference 2) 1⟩,
     ⟨[.assign (.indirect 2) [.num 99], .assign (.direct 0) [.read (.copy (.indirect 2))]],.ret⟩]⟩,
    [projectLeft.cfg.signature]⟩,["projectLeft"]⟩ [⟨"projectLeft",projectLeft,[]⟩]

-- Mutate the native result or the ABI observation independently. A new
-- pointer redirects the write. An inconsistent numeric tag cannot do so.
private def transfer (change : Output → Radium.Loc → Output) : Option (List Int) := do
  let m ← caller.launch (ofFields [11,22])
  let (_,callee) ← step m
  let (_,borrowed) ← step callee
  let (_,done) ← step borrowed
  let .returning out [saved] := done.config | none
  let right ← saved.frame.fields[1]?
  let (_,resumed) ← step ⟨.returning (change out right.loc) [saved],done.heap⟩
  let (_,stored) ← step resumed
  let (_,read) ← step stored
  loadFields read.heap saved.frame.fields

#guard transfer (fun r _ => r) == some [99,22,99]
#guard transfer (fun r _ => {r with observation := ofFields [1,11,22]}) == some [99,22,99]
#guard transfer (fun r p => {r with pointer := Radium.encodePtr p}) == some [11,99,99]
#guard transfer (fun r _ => {r with pointer := none}) == none
#guard transfer (fun r p => {r with pointer := Radium.encodePtr (p.shift 1)}) == none

-- A single zero-sized choice has an unambiguous pointer. Distinct ZST
-- fields can have equal addresses and cannot support an ordinal contract.
private def zst := RustType.enumeration ⟨0,1⟩ "Tag" 1 false
private def ambiguous := RustType.product ⟨0,1⟩ none [(0,zst),(0,zst)]
private def aliasTest (owner : RustType) : Option String :=
  let code : Body := ⟨⟨⟨[refTo owner],refTo zst,false⟩,[],[
    ⟨[],.unreachable⟩]⟩,[]⟩
  match (Svr.VC.Source.mk code [] []).validate with
  | .error err => some err
  | _ => none

#guard aliasTest ambiguous == some "multiple zero-sized return projections may have the same pointer"
#guard aliasTest (.product ⟨0,1⟩ none [(0,zst)]) == none

run_meta Alaya.Language.audit [``Address.deref_origin, ``Address.decode,
  ``Svr.Logic.Memory.At.storePointer, ``Svr.Logic.Memory.pointsTo_deref]

end SvrTest.Pointers
