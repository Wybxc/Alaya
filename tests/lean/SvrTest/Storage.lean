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
private def pointer : RustType := .pointer ⟨8,8⟩ .exclusive byte
private def writePair : Statement := .assign (.direct localPair) [.num 4,.num 8]
private def readSlot (i : Nat) : Statement :=
  .assign (.direct 0) [.read (.copy ⟨localPair,[.field (i-1)]⟩)]
private def borrow : Statement := .borrow ptr ⟨localPair,[.field 0]⟩
private def deref : Statement := .assign (.direct 0) [.read (.copy (.indirect ptr))]
private def code (ss : List Statement) : Body :=
  ⟨⟨⟨[],byte,false⟩,[pair,pointer,pointer],[⟨ss,.ret⟩]⟩,[]⟩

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

-- The physical bytes can remain, but moves remove exactly their logical
-- initialization. The sibling is still readable, including by a second move.
private def left : Place := ⟨localPair,[.field 0]⟩
private def moveLeft : Statement := .assign (.direct 0) [.read (.move left)]
private def whole : Statement := .assign (.direct localPair) [.read (.move (.direct localPair))]
#guard execute [writePair, moveLeft] == .returned [.plain 4]
#guard execute [writePair, moveLeft, readSlot 2] == .returned [.plain 8]
#guard execute [writePair, moveLeft, readSlot 1] == .fault
#guard execute [writePair, moveLeft, moveLeft] == .fault
#guard execute [writePair, moveLeft, whole] == .fault
#guard execute [writePair, moveLeft, borrow] == .fault
#guard execute [writePair, borrow, .assign (.direct 0) [.read (.move (.indirect ptr))]] == .fault
#guard execute [writePair, moveLeft, .assign left [.num 5], whole, readSlot 1] == .returned [.plain 5]
#guard check [writePair, moveLeft, readSlot 2] == none
#guard check [writePair, moveLeft, whole] == some "bb0[2]: uninitialized field 1"
#guard check [writePair, moveLeft, .assign left [.num 5], whole] == none
#guard check [writePair, .assign (.direct localPair) [.read (.move left), .read (.copy left)]] ==
  some "bb0[1]: uninitialized field 1"

private def afterTerminator (term : Terminator) (imports : List Signature := []) : Bool :=
  let cfg := {(code []).cfg with blocks := [⟨[writePair],term⟩,⟨[readSlot 1],.ret⟩]}
  (Plan.build ⟨⟨cfg,imports⟩,[],[]⟩).toOption.isSome

#guard !afterTerminator (.switch (.read (.move left)) [] 1)
#guard afterTerminator (.switch (.read (.copy left)) [] 1)
#guard !afterTerminator (.call 0 [.value (.read (.move left))] (.value (.direct 0)) 1) [⟨[byte],byte,false⟩]
#guard afterTerminator (.call 0 [.value (.read (.copy left))] (.value (.direct 0)) 1) [⟨[byte],byte,false⟩]

-- Neither the original storage nor a fresh allocation at the same offset
-- can be reached through the retired pointer.
#guard execute [.live ptr, writePair, borrow, deref] == .returned [.plain 4]
#guard execute [writePair, borrow, .live ptr, deref] == .fault
#guard execute [.live ptr, writePair, borrow, .dead ptr, deref] == .fault
#guard execute [.live ptr, writePair, borrow, .dead ptr, .live ptr, deref] == .fault

private def nested : Source :=
  let ss := [Statement.live ptr, .live child, writePair, borrow,
    .borrow child (.indirect ptr), .dead ptr, .assign (.direct 0) [.read (.copy (.indirect child))],
    .dead child, .dead localPair]
  let ss := Statement.live localPair :: ss
  ⟨code ss, [⟨0,some 10,⟨0,4⟩,none,[⟨0,8⟩]⟩,⟨1,some 11,⟨0,5⟩,none,[⟨0,8⟩]⟩], []⟩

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

-- A destructor receives an exclusive view of all fields, including
-- scalar-only records. An old drop terminator after a move is inert.
private def record := RustType.product ⟨2,1⟩ (some "Record") [(0,byte),(1,byte)] true
private def glue (t : RustType) : Svr.Rust.Signature :=
  ⟨[.pointer ⟨8,8⟩ .exclusive t],.product ⟨0,1⟩ none [],false⟩

private def destructorPlan (ss : List Statement) (finish : Terminator)
    (receiver : RustType := record) : Option String :=
  let b : Body := ⟨⟨⟨[],byte,false⟩,[record,record],
    [⟨[.assign (.direct 0) [.num 0],writePair] ++ ss,finish⟩,
      ⟨[],.destroy 0 (.direct 2) 2⟩,⟨[],.ret⟩]⟩,[glue receiver]⟩
  match Plan.build ⟨b,[],[]⟩ with
  | .ok _ => none
  | .error msg => some msg

private def cleanup : Terminator := .destroy 0 (.direct 1) 1
#guard destructorPlan [] cleanup == none
#guard destructorPlan [.assign (.direct 2) [.read (.move (.direct 1))]] cleanup == none
#guard destructorPlan [] .ret == some "bb0[2]: undischarged destructor at return"
#guard destructorPlan [writePair] cleanup == some "bb0[2]: overwriting a record requires its destructor"
#guard destructorPlan [] cleanup pair == some "bb0[2]: incompatible destructor or receiver"
#guard (destructorPlan [.assign (.direct 2) [.read (.copy (.direct 1))]] cleanup).isSome
#guard (destructorPlan [.assign (.direct 0) [.read (.move ⟨1,[.field 0]⟩)]] cleanup).isSome

private def dropBorrowed (next : Statement) (extraEntry : Bool := false) : Option String :=
  let dest := Place.indirect 1
  let sectionStart : Terminator := if extraEntry then
    .switch (.num 0) [(0,1)] 2 else .jump 1
  let sig : Svr.Rust.Signature := ⟨[.pointer ⟨8,8⟩ .exclusive record,record],byte,false⟩
  let b : Body := ⟨⟨sig,[],
    [⟨[.assign (.direct 0) [.num 0]],sectionStart⟩,
     ⟨[],.destroy 0 dest 2⟩,⟨[next],.ret⟩]⟩,[glue record]⟩
  match Plan.build ⟨b,[],[]⟩ with
  | .ok _ => none
  | .error msg => some msg

private def replace : Statement := .assign (.indirect 1) [.read (.move (.direct 2))]
#guard dropBorrowed replace == none
#guard (dropBorrowed replace true).isSome
#guard (dropBorrowed .nop).isSome
#guard (dropBorrowed (.assign (.indirect 1) [.num 1,.num 2])).isSome

-- A plain wrapper can move either field independently. Never retire or
-- overwrite the other field while it still owes a destructor. The
-- declaration order is deliberately different from the physical order.
private def wrapper := RustType.product ⟨5,1⟩ (some "Outer")
  [(3,record),(2,byte),(0,.product ⟨2,1⟩ none [(0,record)])]
private def first := Place.field (.direct 1) 0
private def last := Place.field (Place.field (.direct 1) 2) 0

private def dropFields (ss : List Statement) (release : Bool := true) : Option String :=
  let sig : Svr.Rust.Signature := ⟨[wrapper],byte,false⟩
  let b : Body := ⟨⟨sig,[record,wrapper],
    [⟨[.assign (.direct 0) [.num 0]] ++ ss,.destroy 0 first 1⟩,
     ⟨[],if release then .destroy 0 last 2 else .jump 2⟩,
     ⟨[],.destroy 0 (.direct 2) 3⟩,⟨[],.ret⟩]⟩,[glue record]⟩
  match Plan.build ⟨b,[],[]⟩ with
  | .ok _ => none
  | .error msg => some msg

#guard wrapper.valid && wrapper.dropSlots == [0,1,3,4]
#guard dropFields [] == none
#guard dropFields [.assign (.direct 2) [.read (.move last)]] false == none
#guard dropFields [.assign (.direct 2) [.read (.move first)]] == none
#guard dropFields [] false == some "bb3[0]: undischarged destructor at return"
#guard (dropFields [.assign (.direct 3) [.read (.copy (.direct 1))]]).isSome
#guard dropFields [.assign (.direct 0) [.read (.move (last.field 1))]] ==
  some "bb0[1]: cannot partially move a record with a destructor"
#guard dropFields [.assign last [.num 2,.num 3]] ==
  some "bb0[1]: overwriting a record requires its destructor"
#guard dropFields [.live 3,.assign (.direct 3) [.read (.move (.direct 1))],.dead 3] ==
  some "bb0[3]: retiring a record without calling its destructor"

-- The outer callback runs before the inner record callbacks. Neither
-- the order in memory nor intermediate live flags may reorder that work.
private def parent := RustType.product ⟨5,1⟩ (some "Parent")
  [(3,record),(2,byte),(0,.product ⟨2,1⟩ none [(0,record)])] true

private def parentPlan (children : List BasicBlock) (runParent : Bool := true) : Option String :=
  let sig : Svr.Rust.Signature := ⟨[parent],byte,false⟩
  let start := if runParent then Terminator.destroy 0 (.direct 1) 1 else .jump 1
  let b : Body := ⟨⟨sig,[],⟨[.assign (.direct 0) [.num 0]],start⟩ :: children⟩,
    [glue parent,glue record]⟩
  match Plan.build ⟨b,[],[]⟩ with
  | .ok _ => none
  | .error msg => some msg

private def front : BasicBlock := ⟨[],.destroy 1 first 2⟩
private def back : BasicBlock := ⟨[],.destroy 1 last 3⟩
private def done : BasicBlock := ⟨[],.ret⟩

#guard parent.valid
#guard parentPlan [front,back,done] == none
#guard parentPlan [done] == some "bb1[0]: missing field destructor"
#guard parentPlan [back,front,done] == some "bb1[0]: invalid field destructor order"
#guard parentPlan [front,front,done] == some "bb2[0]: invalid field destructor order"
#guard parentPlan [{front with statements := [.nop]},back,done] ==
  some "bb1[0]: interrupted field destruction"
#guard parentPlan [front,back,done] false ==
  some "bb1[0]: cannot partially move a record with a destructor"

run_meta Alaya.Language.audit [``Svr.Semantics.Storage.dead, ``Svr.Semantics.Storage.fresh, ``forget_disjoint,
  ``retired_register]

end SvrTest.Storage
