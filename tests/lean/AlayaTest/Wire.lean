import Alaya.Protocol.Wire
import Alaya.Transform.Reduction
import AlayaTest.Math.Modules

namespace AlayaTest.Wire
open AlayaTest.Math Alaya Alaya.Wire Laws.Math.Inputs AlayaTest.Inputs

/-- Check the exact serialized bytes, decode the independent sample, then check
the result against the default library. The files include a final newline. -/
private def fixture (text : String) (n : Nat) (raw : Raw) (expected : String) : Bool := Id.run do
  unless text == encode n raw ++ "\n" do return false
  let .ok (params, input) := decode text | return false
  unless (params, input) == (n, raw) do return false
  match check Prelude.sig params [] input with
  | .ok c => return formatTy c.ty.erase == expected && c.term.erase == raw
  | .error e => return diagnostic e == expected

#guard fixture (include_str "../../fixtures/wire/add-zero.json") 0 addZero "Prop"
#guard fixture (include_str "../../fixtures/wire/assoc.json") 1 (assoc (.param 0)) "Prop"
#guard fixture (include_str "../../fixtures/wire/binders.json") 0 nested "(Nat → (Nat → Nat))"
#guard fixture (include_str "../../fixtures/wire/double.json") 0 evenGoal "Prop"
#guard fixture (include_str "../../fixtures/wire/even.json") 0 even "(Nat → Prop)"
#guard fixture (include_str "../../fixtures/wire/map.json") 0 sample "List Bool"
#guard fixture (include_str "../../fixtures/wire/bad-map.json") 0 badSample "type: expected List Nat, got List Bool"
#guard fixture (include_str "../../fixtures/wire/unbound.json") 0 (.var 0) "scope: unbound variable #0"

private def normalized (text : String) : Except String String := do
  let (n, input) ← decode text
  let checked ← (check Prelude.sig n [] input).mapError diagnostic
  let .normal term := checked.term.normalize 256 | throw "step budget exhausted"
  return encode n term.erase

#guard (normalized (include_str "../../fixtures/wire/binders.json")).toOption ==
  some r#"["alaya/1",0,["lam",["con","Nat",[]],["lam",["con","Nat",[]],["var",1]]]]"#
#guard (decode (encode 0 swapped)).toOption == some (0, swapped)
#guard (decode r#"["alaya/2",0,["var",1]]"#).toOption.isNone
#guard (decode r#"["alaya/1",0,["var",-1]]"#).toOption.isNone
#guard (decode r#"["alaya/1",0,["var",1,2]]"#).toOption.isNone
#guard (decode r#"["alaya/1",0,["trust","True"]]"#).toOption.isNone
#guard encode 0 (Modules.source.promote Modules.intoLeft).erase ==
       encode 0 (Modules.source.promote Modules.intoRight).erase
#guard encode 0 Modules.source.erase == encode 0 addZero

end AlayaTest.Wire
