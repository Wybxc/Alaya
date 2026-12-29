import Svr.Semantics.Radium
import Svr.Semantics.Boundary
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

private def i16 : Svr.Rust.Range := ⟨-32768,32767⟩
private def view : Svr.Semantics.Boundary.View := ⟨1,i16⟩
private def pair := signed.pack [-2,42]
#guard i16.word == signed
#guard i16.Representable
#guard ¬(Svr.Rust.Range.mk 0 (2^128)).Representable
#guard ¬(Svr.Rust.Range.mk 1 0).Representable
#guard (view.observe pair).map (fun r => [r 0,r 1,r 2]) == some [42,-2,42]
#guard (view.observe (pair.drop 1)).isNone
#guard (view.observe (pair.set 0 ⟨.poison,.readers 0⟩)).isNone
#guard (view.observe (pair.set 0 ⟨.plain 0,.writer⟩)).isNone
#guard (view.observe (signed.pack [42])).isNone
#guard (signed.writeAt pair 1 (-24)).bind signed.readAll == some [-2,-24]

private def p : Loc := ⟨.alloc 3, 4096⟩
#guard decodePtr (pointerBytes p) == some p
#guard decodePtr ((pointerBytes p).set 3 (.fragment ⟨.alloc 2,4096⟩ 4)) == none
#guard decodePtr ((pointerBytes p).reverse) == none
#guard decodeInt .usize (pointerBytes p) == none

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

private def zero : Layout := ⟨0,2⟩
#guard (Heap.empty.reserve .heap zero).isNone
#guard (Heap.empty.reserve .stack zero).isSome
#guard (Heap.empty.read ⟨.none, 4⟩ zero .sc).isSome
#guard (Heap.empty.read ⟨.none, 2⟩ zero .sc).isNone
#guard (Heap.empty.read Loc.null zero .sc).isNone

run_meta Alaya.Language.audit [``pointer_roundtrip, ``int_roundtrip, ``bool_roundtrip,
  ``IntType.readAt_pack, ``IntType.writeAt_pack, ``IntType.readAll_pack, ``Heap.free_retired,
  ``Heap.Retired.allocateAt, ``Heap.Retired.noRead, ``Heap.Retired.noWrite]

end SvrTest.Radium
