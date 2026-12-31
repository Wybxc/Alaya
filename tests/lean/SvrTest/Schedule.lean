import Svr.VC.Plan

/-! Identical instructions, different lifetime or proof assertions. -/
namespace SvrTest.Schedule
open Svr.Rust Svr.Semantics Svr.VC Svr.Logic

private def byte : RustType := .int ⟨1,1⟩ .u8
private def ptr : RustType := .pointer ⟨8,8⟩ .exclusive byte
private def block : BasicBlock :=
  ⟨[.borrow 4 (.direct 1),
    .assign (.indirect 4) [.num 17],
    .assign (.direct 0) [.read (.copy (.direct 1))]], .ret⟩

private def body : Body := ⟨⟨⟨[byte],byte,false⟩,[byte,byte,ptr],[block]⟩,[]⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def input (n : Nat) : Source :=
  ⟨body,[⟨0,some 98,⟨0,0⟩,none,[⟨0,n⟩]⟩],[]⟩

private def error? (t : Source) :=
  match Plan.build t with
  | .ok _ => none
  | .error msg => some msg

private def image (t : Source) : Image := .root ⟨"borrow",t.body,[]⟩

-- A mistimed expiry never changes execution, even when the trace is rejected.
example (i j fuel : Nat) (s : Values) :
    (image (input i)).run fuel s = (image (input j)).run fuel s := rfl

example : (match (image (input 1)).run 4 (ofFields [8]) with
    | .returned r => some (r 0)
    | _ => none) = some 17 := rfl

#guard error? (input 2) == none
#guard error? (input 1) == some "bb0[1]: no live loan for _4"
#guard error? (input 3) == some "bb0[2]: access to a suspended place"
#guard error? (input 4) == some "invalid loan or NLL endpoint"
#guard error? {(input 2) with loans := []} == some "borrow without compiler loan"

-- Writes to a holder replace stale bits left by an earlier NLL expiry.
private def reuse : Source :=
  let stmts := [
    Statement.borrow 5 (.direct 1),
    .borrow 4 (.direct 2),
    .transfer 4 5,
    .assign (.indirect 5) [.num 12],
    .assign (.direct 0) [.read (.copy (.direct 2))]]
  ⟨⟨⟨⟨[byte,byte],byte,false⟩,[byte,ptr,ptr],[⟨stmts,.ret⟩]⟩,[]⟩,
    [⟨0,some 99,⟨0,0⟩,none,[⟨0,1⟩]⟩, ⟨1,some 100,⟨0,1⟩,none,[⟨0,4⟩]⟩],[]⟩

#guard error? reuse == none
example : (match (image reuse).run 6 (ofFields [1,1]) with
    | .returned r => some (r 0)
    | _ => none) = some 12 := rfl

-- Swapping the compiler's numbering leaves both the program and its
-- observable behavior untouched. The logical token follows the new table.
private def reordered : Source := {reuse with loans :=
  [⟨0,some 100,⟨0,1⟩,none,[⟨0,4⟩]⟩, ⟨1,some 99,⟨0,0⟩,none,[⟨0,1⟩]⟩]}

example (fuel : Nat) (s : Values) :
    (image reuse).run fuel s = (image reordered).run fuel s := rfl
#guard error? reordered == none
#guard reservation reuse.loans ⟨0,0⟩ == 0
#guard reservation reordered.loans ⟨0,0⟩ == 1
#guard error? {reuse with loans := reuse.loans ++ reuse.loans} ==
  some "multiple loans at reservation"

private def markers : Source :=
  let m := BasicBlock.mk [.marker, .marker, .assign (.direct 0) [.num 0]] .ret
  ⟨{body with cfg.blocks := [m]}, [],
    [{point := ⟨0,1⟩, visible := [], steps := [(none,.auto)]},
     {point := ⟨0,0⟩, visible := [], steps := [(none,.hole)]}]⟩

#guard error? markers == none
#guard (match inspect markers (entry markers.body) with
        | .ok {marks := {steps := [.math .hole none], ..}, ..} => true
        | _ => false)
#guard error? {markers with proofs := markers.proofs.reverse} == none
#guard error? {markers with proofs := markers.proofs.drop 1} == some "missing proof script"
#guard error? {markers with proofs := markers.proofs ++ markers.proofs} ==
  some "ambiguous proof script"

end SvrTest.Schedule
