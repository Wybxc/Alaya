import Svr.VC.Plan

/-! Identical instructions, different lifetime or proof assertions. -/
namespace SvrTest.Schedule
open Svr.Rust Svr.Semantics Svr.VC Svr.Logic

private def byte : Range := ⟨0,255⟩
private def block : BasicBlock :=
  ⟨[.borrow 4 ⟨none,0⟩ 1,
    .assign ⟨some 4,0⟩ [.num 17],
    .assign ⟨none,1⟩ [.read ⟨none,0⟩]], .ret⟩

private def body : Body := ⟨⟨⟨[byte],[byte],[],false⟩,[],[block]⟩,[]⟩

private def input (n : Nat) : Source :=
  ⟨body,[⟨0,98,⟨0,0⟩,none,[⟨0,n⟩]⟩],[]⟩

private def error? (t : Source) :=
  match Plan.build t with
  | .ok _ => none
  | .error msg => some msg

private def image (t : Source) : Image := .link "borrow" t.body []

-- A mistimed expiry never changes execution, even when the trace is rejected.
example (i j fuel : Nat) (s : Store) :
    (image (input i)).run fuel s = (image (input j)).run fuel s := rfl

example : (match (image (input 1)).run 4 (fun _ => 8) with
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
    Statement.borrow 5 ⟨none,0⟩ 1,
    .borrow 4 ⟨none,1⟩ 1,
    .transfer 4 5,
    .assign ⟨some 5,0⟩ [.num 12],
    .assign ⟨none,2⟩ [.read ⟨none,1⟩]]
  ⟨⟨⟨⟨[byte,byte],[byte],[],false⟩,[],[⟨stmts,.ret⟩]⟩,[]⟩,
    [⟨0,99,⟨0,0⟩,none,[⟨0,1⟩]⟩, ⟨1,100,⟨0,1⟩,none,[⟨0,4⟩]⟩],[]⟩

#guard error? reuse == none
example : (match (image reuse).run 6 (fun _ => 1) with
    | .returned r => some (r 0)
    | _ => none) = some 12 := rfl

-- Swapping the compiler's numbering leaves both the program and its
-- observable behavior untouched. The logical token follows the new table.
private def reordered : Source := {reuse with loans :=
  [⟨0,100,⟨0,1⟩,none,[⟨0,4⟩]⟩, ⟨1,99,⟨0,0⟩,none,[⟨0,1⟩]⟩]}

example (fuel : Nat) (s : Store) :
    (image reuse).run fuel s = (image reordered).run fuel s := rfl
#guard error? reordered == none
#guard reservation reuse.loans ⟨0,0⟩ == 0
#guard reservation reordered.loans ⟨0,0⟩ == 1
#guard error? {reuse with loans := reuse.loans ++ reuse.loans} ==
  some "multiple loans at reservation"

private def markers : Source :=
  let m := BasicBlock.mk [.marker, .marker, .assign ⟨none,1⟩ [.num 0]] .ret
  ⟨{body with cfg.blocks := [m]}, [],
    [⟨⟨0,1⟩,[],[(none,.auto)]⟩, ⟨⟨0,0⟩,[],[(none,.hole)]⟩]⟩

#guard error? markers == none
#guard (match inspect markers (entry markers.body) with
        | .ok {steps := [(.hole, none)], ..} => true
        | _ => false)
#guard error? {markers with proofs := markers.proofs.reverse} == none
#guard error? {markers with proofs := markers.proofs.drop 1} == some "missing proof script"
#guard error? {markers with proofs := markers.proofs ++ markers.proofs} ==
  some "ambiguous proof script"

end SvrTest.Schedule
