import Svr.Semantics
import Alaya.Language.Audit

open Svr.Semantics Svr.Rust

namespace SvrTest.Semantics

def byte : Range := ⟨0,255⟩
def s : Store := fun | 0 => 91 | 1 => 12 | _ => 5000

private def single (stmts : List Statement) (last : Terminator) : Image :=
  .link "test" ⟨⟨⟨[byte,byte], [byte,byte], [], false⟩, [], [⟨stmts,last⟩]⟩, []⟩ []

private def swap := single [
  .assign ⟨none,0⟩ [.read ⟨none,1⟩, .read ⟨none,0⟩],
  .marker 13,
  .assign ⟨none,2⟩ [.read ⟨none,0⟩, .read ⟨none,1⟩]] .ret

example : swap.run 3 s = .timeout := rfl
example : (single [] .unreachable).run 1 s = .fault := rfl
example : (single [.assign ⟨none,2⟩ [.num 256]] .ret).run 1 s = .fault := rfl
example : (single [] (.assert (.num 0) 0)).run 1 s = .fault := rfl

-- The writes are simultaneous. The third cell is a private temporary.
example : (match swap.run 4 s with
    | .returned r => some [r 0, r 1, r 2]
    | _ => none) = some [12,91,0] := by rfl

private def callSwap : Image :=
  let callee := swap.body.cfg.layout
  let block := BasicBlock.mk [] (.call 0 [.value (.read ⟨none,0⟩), .value (.read ⟨none,1⟩)]
    (.value ⟨none,2⟩) 1)
  .link "caller" ⟨⟨callee, [], [block, ⟨[], .ret⟩]⟩, [callee]⟩ [swap]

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
#guard decodeABI [⟨0,1⟩] [.plain 2] == none
#guard decodeABI [⟨-32768,32767⟩,byte] [.plain 254,.plain 255,.plain 3] == some [-2,3]
#guard decodeABI [] [] == some []
#guard decodeABI [] [.plain 0] == none

run_meta Alaya.Language.audit [``deterministic, ``marker_skip, ``Path.progress, ``Path.returns,
  ``Runs.unique, ``Image.invalid_input, ``decode_encodeABI, ``materialize_return, ``materialize_assign]

end SvrTest.Semantics
