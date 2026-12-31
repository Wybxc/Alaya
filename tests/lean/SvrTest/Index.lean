import Svr.Logic.Program.General

/-! A nonzero slice offset within one allocation. MIR length checks and
the independently checked physical projection both constrain the read. -/
namespace SvrTest.Index
open Svr.Semantics Svr.Rust

private def element := RustType.int ⟨2,2⟩ .u16
private def buffer := RustType.product ⟨8,2⟩ none
  [(0,element),(2,element),(4,element),(6,element)]

private def replaceAt (replacement : Int) : Image :=
  let len := RustType.int ⟨8,8⟩ .usize
  let atIndex : Operand := .read (.copy (.direct 2))
  let body : BasicBlock := ⟨[
    .sliceLen (.direct 3) 1,
    .loadIndex (.direct 0) (.slice 1) atIndex,
    .storeIndex (.slice 1) atIndex (.num replacement)],.ret⟩
  .root ⟨"replaceAt",⟨⟨⟨[.slice ⟨16,8⟩ ⟨2,2⟩ .u16,len],element,false⟩,[len],[body]⟩,[]⟩,[]⟩

private def exercise (i v : Int) : Option (Int × List Int) := do
  let (xs,h) ← reserveObjects .empty [buffer]
  let t ← storeFields h xs [500,10,40,600]
  let startAt ← xs[1]?
  let s ← start (replaceAt v) t [startAt] (ofFields [2,i])
  let (_,s) ← step s
  let (_,s) ← step s
  let (_,s) ← step s
  let (_,s) ← step s
  let .returning r [] := s.config | none
  return (r.observation 0,← loadFields s.heap xs)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
#guard exercise 1 7 == some (40,[500,10,7,600])
#guard exercise 0 8 == some (10,[500,8,40,600])
-- Within the allocation, outside the slice.
#guard exercise 2 3 == none
#guard exercise (-1) 3 == none
#guard exercise 1 65536 == none

end SvrTest.Index
