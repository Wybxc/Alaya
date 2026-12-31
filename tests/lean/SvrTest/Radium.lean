import Svr.Semantics.Radium
import Svr.Semantics.Frame
import Alaya.Language.Audit

namespace SvrTest.Radium
open Svr.Semantics.Radium

private def signed : IntType := ⟨.w16,true⟩
private def full : IntType := ⟨.w128,false⟩
private def start : Value := [.plain 254,.plain 255]
private def next : Value := [.plain 42,.plain 0]

#guard encodeInt signed (-2) == some start
#guard decodeInt signed start == some (-2)
#guard decodeInt signed [.plain 1,.poison] == none
#guard decodeInt signed [.plain 1] == none
#guard decodeBool [.plain 2] == none
#guard encodeInt signed 32768 == none
#guard encodeInt signed (-32769) == none
#guard (encodeInt full (2^128-1)).bind (decodeInt full) == some (2^128-1)

private def i16 : Svr.Rust.ScalarType := ⟨⟨2,2⟩,true,.integer⟩
private def pair := signed.pack [-2,42]
private def observe (data : Chunk) : Option Svr.Semantics.Values := do
  let fields := [Svr.Semantics.Field.mk ⟨.alloc 0,16⟩ i16, ⟨⟨.alloc 0,18⟩,i16⟩]
  let h : Heap := ⟨[⟨16,data.length,.stack,some data⟩]⟩
  let xs ← Svr.Semantics.loadFields h fields
  return Svr.Semantics.ofFields ((← xs[1]?) :: xs)
#guard i16.word == signed
#guard i16.Representable
#guard ¬(Svr.Rust.ScalarType.mk ⟨16,16⟩ false (.tag (2^128+1))).Representable
#guard ¬(Svr.Rust.ScalarType.mk ⟨1,1⟩ false (.tag 0)).Representable
#guard (observe pair).map (fun r => [r 0,r 1,r 2]) == some [42,-2,42]
#guard (observe (pair.drop 1)).isNone
#guard (observe (pair.set 0 ⟨.poison,.readers 0⟩)).isNone
#guard (observe (pair.set 0 ⟨.plain 0,.writer⟩)).isNone
#guard (observe (signed.pack [42])).isNone
#guard (signed.writeAt pair 1 (-24)).bind signed.readAll == some [-2,-24]

private def p : Loc := ⟨.alloc 3, 4096⟩
#guard decodePtr (pointerBytes p) == some p
#guard decodePtr ((pointerBytes p).set 3 (.fragment ⟨.alloc 2,4096⟩ 4)) == none
#guard decodePtr ((pointerBytes p).reverse) == none
#guard decodeInt .usize (pointerBytes p) == none

private def plainAddr := encodeNat 8 16
private def damaged := (pointerBytes p).set 3 (.fragment ⟨.alloc 2,4096⟩ 4)
#guard decodeRawPtr (pointerBytes p) == some p
#guard decodeRawPtr plainAddr == some ⟨.none,16⟩
#guard decodeRawPtr (encodeNat 8 0) == some Loc.null
#guard decodeRef (encodeNat 8 0) == none
#guard decodeRef (pointerBytes Loc.null) == none
#guard decodeRef plainAddr == some ⟨.none,16⟩
#guard (decodeRawPtr damaged).map Loc.provenance == some .none
#guard decodeRawPtr (plainAddr.set 1 .poison) == none
#guard decodeRawPtr (plainAddr.drop 1) == none
#guard (OpType.fnPtr.decode plainAddr).isNone
#guard (OpType.fnPtr.decode damaged).isNone

private def typed : Option Bool := do
  let l := signed.layout
  let (a,uninit) ← Heap.empty.reserve .stack l
  let ptr := pointerBytes a
  let read : MemoryAccess := {address := ptr, type := .int signed, op := .deref}
  let write := {read with op := .assign start, order := .first}
  guard (uninit.perform read).isNone
  guard (uninit.perform {read with order := .first}).isNone
  guard (uninit.perform {write with op := .assign [.poison,.plain 0]}).isNone
  guard (uninit.perform {write with type := .bool, op := .assign [.plain 2]}).isNone
  let (.resume finish,locked) ← uninit.perform write | none
  guard (finish == {write with order := .second})
  guard (locked.perform read).isNone
  guard (locked.perform write).isNone
  guard (locked.free .stack a l).isNone
  let (.done [],ready) ← locked.perform finish | none
  let (.resume release,shared) ← ready.perform {read with order := .first} | none
  guard (release == {read with order := .second})
  guard (shared.perform write).isNone
  let (.done observed,restored) ← shared.perform release | none
  guard (observed == start && restored == ready)
  guard (ready.perform release).isNone
  guard (ready.perform {read with address := encodeNat 8 a.addr.toNat}).isNone
  let dead ← ready.free .stack a l
  let (_,fresh) ← dead.allocateAt .stack a.addr l next
  guard (fresh.perform read).isNone
  guard (fresh.perform write).isNone
  let alias := pointerBytes (a.shift 1)
  return (fresh.perform {read with address := alias, type := .bool}).isNone

#guard typed == some true

private def pointers : Option Bool := do
  let (a,h) ← Heap.empty.reserve .stack IntType.usize.layout
  let ptr := pointerBytes a
  let init : MemoryAccess := {address := ptr, type := .ref, op := .assign ptr}
  guard (h.perform {init with op := .assign (pointerBytes Loc.null)}).isNone
  let (.done [],written) ← h.perform init | none
  let read := {init with op := .deref}
  let (.done v,_) ← written.perform read | none
  guard (v == ptr)
  guard (written.perform {read with type := .int .usize}).isNone
  let (.done [],cleared) ← written.perform {init with type := .ptr, op := .assign (encodeNat 8 0)} | none
  guard (cleared.perform read).isNone
  let (.done raw,_) ← cleared.perform {read with type := .ptr} | none
  return raw == pointerBytes Loc.null

#guard pointers == some true

private def exercise : Option Bool := do
  let l := signed.layout
  let (a, h) ← Heap.empty.allocateAt .heap 16 l start
  guard (h.read (a.shift 1) l .sc).isNone
  guard (h.allocateAt .stack 16 l start).isNone
  guard (h.read ⟨.none,16⟩ l .sc).isNone
  guard (h.read (Loc.fn 16) l .sc).isNone
  guard (h.offset a l 1 == some (a.shift 2))
  guard (h.read (a.shift 2) l .sc).isNone
  guard (h.offset a l 2).isNone
  let (_, shared) ← h.read a l .first
  let (_, twice) ← shared.read a l .first
  guard (twice.write a l .sc next).isNone
  guard (twice.free .heap a l).isNone
  let (_, once) ← twice.read a l .second
  guard (once.write a l .first next).isNone
  let (old, ready) ← once.read a l .second
  guard (old == start && h == ready)
  guard (ready.read a l .second).isNone
  guard (ready.write a l .second next).isNone
  let writing ← ready.write a l .first next
  guard (writing.read a l .sc).isNone
  guard (writing.write a l .sc start).isNone
  let committed ← writing.write a l .second next
  let (result, final) ← committed.read a l .sc
  guard (result == next)
  guard (final.free .stack a l).isNone
  let dead ← final.free .heap a l
  guard (dead.free .heap a l).isNone
  let (b, live) ← dead.allocateAt .heap a.addr l start
  guard (a != b && a.addr == b.addr && live.valid b && !live.valid a)
  guard (live.read a l .sc).isNone
  guard (live.write a l .sc next).isNone
  let (now, _) ← live.read b l .sc
  return now == start

#guard exercise == some true

private def consecutiveFrames : Option Bool := do
  let l := signed.layout
  let (owner,h) ← Heap.empty.allocate .heap l start
  let (old,outer) ← h.allocate .stack l next
  let (inner,nested) ← outer.allocate .stack l start
  let outOfOrder := nested.close ⟨h.blocks.length,1⟩
  guard (!outOfOrder.valid old && outOfOrder.valid inner && outOfOrder.valid owner)
  guard ((outOfOrder.read inner l .sc).map Prod.fst == some start)
  let resumed := nested.close ⟨outer.blocks.length,1⟩
  guard (resumed.high == outer.high && resumed.valid old && !resumed.valid inner)
  let retired := resumed.close ⟨h.blocks.length,1⟩
  guard (outOfOrder.close ⟨outer.blocks.length,1⟩ == retired)
  guard (retired.high == h.high && retired.valid owner && !retired.valid old)
  let (fresh,live) ← retired.allocate .stack l start
  guard (fresh.addr == old.addr && fresh.provenance != old.provenance)
  guard (live.read old l .sc).isNone
  guard (live.write old l .sc next).isNone
  guard ((live.read owner l .sc).map Prod.fst == some start)
  return (live.read fresh l .sc).map Prod.fst == some start

#guard consecutiveFrames == some true

private def zero : Layout := ⟨0,2⟩
#guard (Heap.empty.reserve .heap zero).isNone
#guard (Heap.empty.reserve .stack zero).isSome
#guard (Heap.empty.read ⟨.none, 4⟩ zero .sc).isSome
#guard (Heap.empty.read ⟨.none, 2⟩ zero .sc).isNone
#guard (Heap.empty.read Loc.null zero .sc).isNone

run_meta Alaya.Language.audit [``pointer_roundtrip, ``int_roundtrip, ``bool_roundtrip,
  ``IntType.readAt_pack, ``IntType.writeAt_pack, ``IntType.readAll_pack, ``Heap.free_retired,
  ``OpType.roundtrip, ``OpType.load_at, ``OpType.store_at, ``detached, ``nonnull,
  ``Heap.close_commute, ``Heap.close_cons, ``Heap.close_later, ``Heap.close_congr, ``Heap.close_retired,
  ``Heap.perform_provenance, ``Heap.Retired.alias, ``Heap.Retired.allocateAt,
  ``Heap.Retired.free, ``Heap.Retired.read, ``Heap.Retired.write, ``Heap.Retired.perform,
  ``Heap.Retired.noRead, ``Heap.Retired.noWrite, ``Heap.Retired.noPerform]

end SvrTest.Radium
