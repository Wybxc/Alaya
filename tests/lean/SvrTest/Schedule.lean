import Svr.VC.Plan

/-! Identical instructions, different lifetime or proof assertions. -/
namespace SvrTest.Schedule
open Svr.Rust Svr.Semantics Svr.VC Svr.Logic

private def byte : Range := ⟨0,255⟩
private def block : BasicBlock :=
  ⟨[.borrow 0 4 ⟨none,0⟩ 1,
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
    Statement.borrow 0 5 ⟨none,0⟩ 1,
    .borrow 1 4 ⟨none,1⟩ 1,
    .transfer 4 5,
    .assign ⟨some 5,0⟩ [.num 12],
    .assign ⟨none,2⟩ [.read ⟨none,1⟩]]
  ⟨⟨⟨⟨[byte,byte],[byte],[],false⟩,[],[⟨stmts,.ret⟩]⟩,[]⟩,
    [⟨0,99,⟨0,0⟩,none,[⟨0,1⟩]⟩, ⟨1,100,⟨0,1⟩,none,[⟨0,4⟩]⟩],[]⟩

#guard error? reuse == none
example : (match (image reuse).run 6 (fun _ => 1) with
    | .returned r => some (r 0)
    | _ => none) = some 12 := rfl

end SvrTest.Schedule
