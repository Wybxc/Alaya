import Svr.VC.Plan
import Svr.Semantics.ABI
import Alaya.Language.Audit

/-! Physical storage tests use a CFG directly. Permission replay is checked
separately so it cannot hide a successful physical read from a dead slot. -/
namespace SvrTest.Storage
open Svr.Rust Svr.Semantics Svr.VC

private def localPair : Nat := 1
private def ptr : Nat := 2
private def child : Nat := 3
private def byte : RustType := .int ⟨1,1⟩ .u8
private def pair : RustType := .product ⟨2,1⟩ none [(0,byte),(1,byte)]
private def pointer : RustType := .pointer ⟨8,8⟩ false byte
private def writePair : Statement := .assign (.direct localPair) [.num 4,.num 8]
private def readSlot (i : Nat) : Statement :=
  .assign (.direct 0) [.read ⟨localPair,[.field (i-1)]⟩]
private def borrow : Statement := .borrow ptr ⟨localPair,[.field 0]⟩
private def deref : Statement := .assign (.direct 0) [.read (.indirect ptr)]
private def code (ss : List Statement) : Body :=
  ⟨⟨⟨[],byte⟩,[pair,pointer,pointer],[⟨ss,.ret⟩]⟩,[]⟩

private def execute (ss : List Statement) : ByteResult :=
  (Image.root ⟨"stack",code ss,[]⟩).runBytes (ss.length + 1) []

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
#guard execute [.live localPair, .assign ⟨1,[.field 0]⟩ [.num 1], readSlot 2] == .fault
#guard execute [.dead localPair, .dead localPair, .live localPair, writePair, readSlot 2,
  .dead localPair] == .returned [.plain 8]

-- Neither the original storage nor a fresh allocation at the same offset
-- can be reached through the retired pointer.
#guard execute [.live ptr, writePair, borrow, deref] == .returned [.plain 4]
#guard execute [writePair, borrow, .live ptr, deref] == .fault
#guard execute [.live ptr, writePair, borrow, .dead ptr, deref] == .fault
#guard execute [.live ptr, writePair, borrow, .dead ptr, .live ptr, deref] == .fault

private def nested : Source :=
  let ss := [Statement.live ptr, .live child, writePair, borrow,
    .borrow child (.indirect ptr), .dead ptr, .assign (.direct 0) [.read (.indirect child)],
    .dead child, .dead localPair]
  let ss := Statement.live localPair :: ss
  ⟨code ss, [⟨0,10,⟨0,4⟩,none,[⟨0,8⟩]⟩,⟨1,11,⟨0,5⟩,none,[⟨0,8⟩]⟩], []⟩

-- Parent register storage ends first. The child still reads its original
-- allocation. The NLL schedule later releases child and then parent.
#guard (Plan.build nested).toOption.isSome
#guard (Image.root ⟨"child",nested.body,[]⟩).runBytes 11 [] == .returned [.plain 4]
#guard execute [.live localPair, writePair, borrow, .dead localPair,
  .live localPair, writePair, deref] == .fault

#guard check [.live localPair, writePair, readSlot 1, .dead localPair] == none
#guard check [.live localPair, writePair, .dead localPair, readSlot 1] ==
  some "bb0[3]: unallocated local _1"
#guard check [.live localPair, writePair, .dead localPair, .live localPair, readSlot 1] ==
  some "bb0[4]: uninitialized field 1"
#guard check [.live 0] == some "storage marker outside the local frame"
#guard check [.live 4] == some "storage marker outside the local frame"
#guard check [.dead 5] == some "storage marker outside the local frame"
-- Storage markers now target a complete declaration. A malformed
-- overlapping field layout must be rejected at allocation validation.
private def overlap := RustType.product ⟨2,1⟩ none [(0,byte),(0,byte)]
#guard (Plan.build ⟨{code [.live localPair] with cfg.locals := [overlap]},[],[]⟩).toOption.isNone

run_meta Alaya.Language.audit [``Svr.Semantics.Storage.dead, ``Svr.Semantics.Storage.fresh, ``forget_disjoint,
  ``retired_register]

end SvrTest.Storage
