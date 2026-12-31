import Svr.Semantics
import Alaya.Language.Audit

open Svr.Semantics Svr.Rust

namespace SvrTest.Semantics

def byte : RustType := .int ⟨1,1⟩ .u8
def pair : RustType := .product ⟨2,1⟩ none [(0,byte),(1,byte)]
def s : Values := ofFields [91,12]

private def single (stmts : List Statement) (last : Terminator) : Image :=
  .root ⟨"test",⟨⟨⟨[pair], pair,false⟩, [byte], [⟨stmts,last⟩]⟩, []⟩,[]⟩

private def swap := single [
  .assign (.direct 1) [.read (.copy ⟨1,[.field 1]⟩), .read (.copy ⟨1,[.field 0]⟩)],
  .marker,
  .assign (.direct 0) [.read (.copy (.direct 1))]] .ret

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

example : swap.run 3 s = .timeout := rfl
example : (single [] .unreachable).run 1 s = .fault := rfl
example : (single [.assign (.direct 2) [.num 256]] .ret).run 1 s = .fault := rfl
example : (single [] (.assert (.num 0) 0)).run 1 s = .fault := rfl

-- The writes are simultaneous. A private temporary is not visible at the boundary.
example : (match swap.run 4 s with
    | .returned r => some [r 0, r 1, r 2]
    | _ => none) = some [12,91,0] := by rfl

private def callSwap : Image :=
  let callee := swap.body.cfg.signature
  let block := BasicBlock.mk [] (.call 0 [.value (.read (.copy (.direct 1)))] (.value (.direct 0)) 1)
  .root ⟨"caller",⟨⟨callee, [], [block, ⟨[], .ret⟩]⟩, [callee]⟩,[swap.id]⟩ [swap.entry]

-- The shared budget counts callee instructions, return and resume.
example : callSwap.run 6 s = .timeout := rfl
example : (match callSwap.run 7 s with
    | .returned r => some [r 0, r 1]
    | _ => none) = some [12,91] := by rfl

#guard callSwap.runBytes 7 [.plain 91,.plain 12] == .returned [.plain 12,.plain 91]
#guard callSwap.runBytes 6 [.plain 91,.plain 12] == .timeout
#guard swap.runBytes 4 [.plain 91] == .fault
#guard swap.runBytes 4 [.plain 91,.plain 12,.plain 13] == .fault
#guard swap.runBytes 4 [.plain 91,.poison] == .fault
#guard swap.runBytes 4 [.plain 91,.fragment ⟨.alloc 0,16⟩ 0] == .fault
#guard decodeABI [⟨⟨1,1⟩,false,.boolean⟩] [.plain 2] == none
#guard decodeABI [⟨⟨2,2⟩,true,.integer⟩,⟨⟨1,1⟩,false,.integer⟩] [.plain 254,.plain 255,.plain 3] == some [-2,3]
#guard decodeABI [] [] == some []
#guard decodeABI [] [.plain 0] == none

#guard swap.run 4 (ofFields [91]) == .fault
#guard swap.run 4 (ofFields [91,12,5000]) == .fault
#guard swap.run 4 s == .returned (ofFields [12,91])

-- A single mutable reference must point to the complete native object.
-- Supply arbitrary fields directly at a nested call boundary. All three
-- inputs have two readable bytes with the expected values and types.
private def testView (shapes : List RustType) : Option Result := do
  let sig : Signature := ⟨[.pointer ⟨8,8⟩ .exclusive pair],.product ⟨0,1⟩ none [],false⟩
  let image := Image.root ⟨"read",⟨⟨sig,[],[⟨[],.ret⟩]⟩,[]⟩,[]⟩
  let (fields,h) ← reserveObjects .empty shapes
  let t ← storeFields h fields s.data
  guard (loadFields t fields == some s.data)
  return run 2 (← start image t fields s)

#guard testView [pair] == some (.returned s)
#guard testView [byte,byte] == some .fault
#guard testView [.product ⟨3,1⟩ none [(0,byte),(2,byte)]] == some .fault

run_meta Alaya.Language.audit [``deterministic, ``marker_skip, ``Path.progress, ``Path.returns,
  ``Runs.unique, ``Image.invalid_input, ``decode_encodeABI, ``Svr.Rust.RustType.same_iff]

end SvrTest.Semantics
