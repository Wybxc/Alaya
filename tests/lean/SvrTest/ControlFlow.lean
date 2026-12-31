import Svr.Link.Resolve
import Alaya.Language.Audit

/-! Execution tests deliberately forget any provider order and supply no
termination certificates. The corresponding proofs are checked separately. -/
namespace SvrTest.ControlFlow
open Svr.Rust Svr.Semantics Svr.Protocol

def byte : RustType := .int ⟨1,1⟩ .u8
def signature : Signature := ⟨[byte],byte,false⟩
def test : BasicBlock := ⟨[],.switch (.read (.copy (.direct 1))) [(0,1)] 2⟩
def baseCase (z : Int) : BasicBlock := ⟨[.assign (.direct 0) [.num z]],.ret⟩
def decrement : Statement := .arithmetic (.direct 1) .sub (.read (.copy (.direct 1))) (.num 1) false

def countdown : Body :=
  ⟨⟨signature,[],[test,baseCase 0,⟨[decrement],.jump 0⟩]⟩,[]⟩

def loop : Image := .root ⟨"loop",countdown,[]⟩

def recursion (z : Int) : Body :=
  ⟨⟨signature,[],[test,baseCase z,⟨[decrement],.call 0 [.value (.read (.copy (.direct 1)))] (.value (.direct 0)) 3⟩,
    ⟨[],.ret⟩]⟩,[signature]⟩

def self : Image := .root ⟨"self",recursion 0,["self"]⟩

#guard loop.run 64 (ofFields [12]) == .returned (ofFields [0])
#guard self.run 64 (ofFields [12]) == .returned (ofFields [0])
#guard self.run 32 (ofFields [12]) == .timeout

private def item (id callee : String) (z : Int) : Input.Item :=
  { identity := id, imports := [.direct callee], evidence := none
    requested := .partial, label := id, cfg := (recursion z).cfg
    loans := [], proofs := [], decreases := none
    requires := [], ensures := [], uses := [], operations := []
    contract := .null, applications := .null, source := .null }

private def even := item "even" "odd" 1
private def odd := item "odd" "even" 0

private def parity (defs : List Input.Item) (n : Int) : Option (List Int) := do
  let table ← (Svr.Link.program ⟨[],defs⟩).toOption
  let e ← table.image "even"
  let o ← e.target 0
  guard (o.id == "odd" && (← o.target 0).id == "even")
  let .returned x := e.run 128 (ofFields [n]) | none
  let .returned y := o.run 128 (ofFields [n]) | none
  return [x 0,y 0]

#guard parity [odd,even] 13 == some [0,1]
#guard parity [even,odd] 12 == some [1,0]
#guard parity [odd,even,even] 2 == none
#guard parity [even] 2 == none
#guard (self.target 1).isNone

private def bottom := RustType.never ⟨0,1⟩
private def diverges : Signature := ⟨[],bottom,false⟩

private def jumpTo (out : RustType) (next : Terminator) : Bool :=
  let b : Body := ⟨⟨signature,[out],
    [⟨[],.call 0 [] (.value (.direct 2)) 1⟩,⟨[],next⟩]⟩,[diverges]⟩
  (fetch b b.entry).toOption.isSome

#guard jumpTo bottom .unreachable
#guard !jumpTo byte .unreachable
#guard !jumpTo bottom .ret
#guard diverges.resultChoices == some []
#guard (let b : Body := ⟨⟨diverges,[],[⟨[],.ret⟩]⟩,[]⟩
        (fetch b b.entry).toOption.isNone)

run_meta Alaya.Language.audit [``Image.target_program]

end SvrTest.ControlFlow
