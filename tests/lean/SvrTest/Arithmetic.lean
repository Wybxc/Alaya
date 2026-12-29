import Svr.Semantics
import Svr.Logic.Primitive
import Alaya.Language.Audit

namespace SvrTest.Arithmetic
open Svr.Rust Svr.Semantics Svr.Semantics.Radium

private def byte : Range := ⟨0,255⟩
private def signed : Range := ⟨-128,127⟩
private def bit : Range := ⟨0,1⟩

private def execute (ty : Range) (op : Svr.Rust.Arithmetic) (inputs : Value)
    (flag : Option Range := some bit) (check := false) : ByteResult :=
  let ins := Statement.arithmetic ⟨none,2⟩ op (.read ⟨none,0⟩) (.read ⟨none,1⟩) flag.isSome
  let endBlock := if check then Terminator.assert (.bin .eq (.read ⟨none,3⟩) (.num 0)) 1 else .ret
  let layout := Svr.Rust.Layout.mk [ty,ty] (ty :: flag.toList) [] false
  let b := Body.mk ⟨layout, [], [⟨[ins],endBlock⟩, ⟨[], .ret⟩]⟩ []
  (Image.link "arithmetic" b []).runBytes 3 inputs

-- Read back both fields before any assertion observes the overflow bit.
#guard execute byte .add [.plain 254,.plain 1] == .returned [.plain 255,.plain 0]
#guard execute byte .add [.plain 255,.plain 1] == .returned [.plain 0,.plain 1]
#guard execute byte .sub [.plain 0,.plain 1] == .returned [.plain 255,.plain 1]
#guard execute signed .add [.plain 127,.plain 1] == .returned [.plain 128,.plain 1]
#guard execute signed .sub [.plain 128,.plain 1] == .returned [.plain 127,.plain 1]
#guard execute signed .mul [.plain 128,.plain 255] == .returned [.plain 128,.plain 1]
#guard execute signed .mul [.plain 252,.plain 4] == .returned [.plain 240,.plain 0]
#guard execute byte .add [.plain 255,.plain 1] none == .returned [.plain 0]
#guard execute byte .add [.plain 255,.plain 1] (check := true) == .fault
#guard execute byte .add [.plain 254,.plain 1] (check := true) == .returned [.plain 255,.plain 0]
#guard execute byte .add [.plain 254,.plain 1] (some byte) == .fault

private def limits (ty : IntType) : Bool :=
  ty.overflowing (ty.max + 1) == (ty.min,true) &&
  ty.overflowing (ty.min - 1) == (ty.max,true) &&
  ty.overflowing ty.max == (ty.max,false) &&
  ty.overflowing ty.min == (ty.min,false)

#guard [Width.w8,.w16,.w32,.w64,.w128].all fun w => limits ⟨w,true⟩ && limits ⟨w,false⟩

run_meta Alaya.Language.audit [``IntType.wrap_contains, ``IntType.overflowing_of_fits,
  ``IntType.no_overflow_iff, ``Svr.Logic.assign_exact]

end SvrTest.Arithmetic
