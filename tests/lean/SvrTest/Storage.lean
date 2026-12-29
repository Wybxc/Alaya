import Svr.VC.Plan
import Alaya.Language.Audit

/-! Physical storage tests use a CFG directly. Permission replay is checked
separately so it cannot hide a successful physical read from a dead slot. -/
namespace SvrTest.Storage
open Svr.Rust Svr.Semantics Svr.VC

private def localPair : Local := .slots 1 2
private def ptr : Local := .pointer 1
private def byte : Range := ⟨0,255⟩
private def writePair : Statement := .assign ⟨none,1⟩ [.num 4,.num 8]
private def readSlot (i : Nat) : Statement := .assign ⟨none,0⟩ [.read ⟨none,i⟩]
private def borrow : Statement := .borrow 0 1 ⟨none,1⟩ 1
private def deref : Statement := .assign ⟨none,0⟩ [.read ⟨some 1,0⟩]
private def code (ss : List Statement) : Body :=
  ⟨⟨⟨[], [byte], [], false⟩, [byte,byte], [⟨ss,.ret⟩]⟩, []⟩

private def execute (ss : List Statement) : ByteResult :=
  (Image.link "stack" (code ss) []).runBytes (ss.length + 1) []

private def check (ss : List Statement) : Option String :=
  match Plan.build ⟨code ss,[],[]⟩ with
  | .ok _ => none
  | .error msg => some msg

-- Unmarked temporaries are always live but start uninitialized.
#guard execute [readSlot 1] == .fault
#guard execute [writePair, readSlot 1] == .returned [.plain 4]
#guard execute [writePair, .dead localPair, readSlot 1] == .fault
#guard execute [.live localPair, .dead localPair, writePair, readSlot 1] == .fault
#guard execute [.live localPair, writePair, .dead localPair, readSlot 1] == .fault
#guard execute [.live localPair, writePair, .live localPair, readSlot 1] == .fault
#guard execute [.live localPair, writePair, .dead localPair, .live localPair, readSlot 1] == .fault
#guard execute [.live localPair, .assign ⟨none,1⟩ [.num 1], readSlot 2] == .fault
#guard execute [.dead localPair, .dead localPair, .live localPair, writePair, readSlot 2,
  .dead localPair] == .returned [.plain 8]

-- Neither the original storage nor a fresh allocation at the same offset
-- can be reached through the retired pointer.
#guard execute [.live ptr, writePair, borrow, deref] == .returned [.plain 4]
#guard execute [writePair, borrow, .live ptr, deref] == .fault
#guard execute [.live ptr, writePair, borrow, .dead ptr, deref] == .fault
#guard execute [.live ptr, writePair, borrow, .dead ptr, .live ptr, deref] == .fault

private def nested : Source :=
  let ss := [Statement.live ptr, .live (.pointer 2), writePair, borrow,
    .borrow 1 2 ⟨some 1,0⟩ 1, .dead ptr, .assign ⟨none,0⟩ [.read ⟨some 2,0⟩],
    .dead (.pointer 2), .dead localPair]
  let ss := Statement.live localPair :: ss
  ⟨code ss, [⟨0,10,⟨0,4⟩,none,[⟨0,8⟩]⟩,⟨1,11,⟨0,5⟩,none,[⟨0,8⟩]⟩], []⟩

-- Parent register storage ends first. The child still reads its original
-- allocation. The NLL schedule later releases child and then parent.
#guard (Plan.build nested).toOption.isSome
#guard (Image.link "child" nested.body []).runBytes 11 [] == .returned [.plain 4]
#guard execute [.live localPair, writePair, borrow, .dead localPair,
  .live localPair, writePair, deref] == .fault

#guard check [.live localPair, writePair, readSlot 1, .dead localPair] == none
#guard check [.live localPair, writePair, .dead localPair, readSlot 1] ==
  some "bb0[3]: unallocated storage at slot 1"
#guard check [.live localPair, writePair, .dead localPair, .live localPair, readSlot 1] ==
  some "bb0[4]: uninitialized slot 1"
#guard check [.live (.slots 0 1)] == some "storage marker outside the local frame"
#guard check [.live (.slots 2 2)] == some "storage marker outside the local frame"
#guard check [.live (.slots 1 0)] == some "storage marker outside the local frame"
#guard check [.live localPair, .dead (.slots 2 1)] == some "overlapping local storage markers"

run_meta Alaya.Language.audit [``Svr.Semantics.Storage.dead, ``Svr.Semantics.Storage.fresh, ``forget_slots,
  ``retired_register]

end SvrTest.Storage
