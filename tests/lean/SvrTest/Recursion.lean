import SvrTest.ControlFlow
import Svr.Logic.Program
import Svr.VC.Inspect

/-! Total correctness of a back edge and a self call, for every byte
input. The stack bound is per input. Neither proof unrolls the program. -/
namespace SvrTest.ControlFlow
open Svr.Rust Svr.Semantics Svr.Logic Svr.Logic.Memory Svr.VC LifetimeLogic
open Svr.Logic.Spatial Svr.Spec

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def pc (bb idx : Nat) (written := false) : Control :=
  ⟨⟨bb,idx⟩,[],{vacant := [], initialized := if written then [0,1] else [0]}⟩

private def edge (bb idx : Nat) (written := false) := Edge.mk (pc bb idx written) []
private def scalar : ScalarType := ⟨⟨1,1⟩,false,.integer⟩
private def zero (r : Values) := r = ofFields [0]
private def byteRange (x : Values) := 0 ≤ x 0 ∧ x 0 ≤ 255
private def minus := Rvalue.arithmetic .sub (.slot 0) (.num 1) false
private def zeroCase := Action.assign 1 [scalar] (.fields [.num 0]) (edge 1 1 true)
private def branch := Action.switch (.slot 0) [(0,edge 1 0)] (edge 2 0)
private def dec := Action.assign 0 [scalar] minus (edge 2 1)
private def call := Action.call 0 [.slot 0]
  {loans := [], dest := 1, result := [scalar], resume := .direct (edge 3 0 true)}
private def pred (s : Values) :=
  patch 2 s [0] (values s (exactFields minus)).data

private def events (i : Image) (c : Control) :=
  ((inspect ⟨i.body,[],[]⟩ ⟨c,[]⟩).toOption.getD ⟨.fault,[],[],{},none⟩).events

private theorem ins {i : Image} {c : Control} {a : Action}
    (ok : inspect ⟨i.body,[],[]⟩ ⟨c,[]⟩ = .ok ⟨a,events i c,[],{},none⟩) :
    TypedStatement [] i c [] a (events i c) [] :=
  (inspect_sound ok).instruction i rfl

private theorem fork (i : Image) (test : TypedStatement [] i (pc 0 0) [] branch
    (events i (pc 0 0)) [])
    (init : TypedStatement [] i (pc 1 0) [] zeroCase (events i (pc 1 0)) [])
    (finish : TypedStatement [] i (pc 1 1 true) [] (.ret [.slot 1])
      (events i (pc 1 1 true)) [])
    (endLoan : Returned i.body.cfg.signature [])
    (next : TypedStatement [] i (pc 2 0) [] dec (events i (pc 2 0)) [])
    (size : i.body.fields.length = 2)
    (n : Nat) (s : Values) (ok : byteRange s)
    (positive : byteRange (pred s) → (pred s 0).toNat < (s 0).toNat →
      StmtWP [] i (pc 2 1) [] (pred s) zero n) :
    StmtWP [] i (pc 0 0) [] s zero n := by
  by_cases eq : s 0 = 0
  · refine test.switch (e := edge 1 0) (by change select (s 0) _ _ = _; rw [eq]; rfl) ⟨[],.nil _,?_⟩
    refine init.assign (by change 0 ≤ (0 : Int) ∧ (0 : Int) ≤ 255 ∧ True; decide) ⟨[],.nil _,?_⟩
    refine finish.ret endLoan ?_
    rw [size]
    rfl
  · refine test.switch (e := edge 2 0) ?_ ⟨[],.nil _,?_⟩
    · simp [Scalar.eval,select,eq]
    have decreases : pred s 0 = s 0 - 1 := rfl
    have bounds := ok
    unfold byteRange at bounds
    refine next.assign ?_ ⟨[],.nil _,?_⟩
    · change 0 ≤ s 0 - 1 ∧ s 0 - 1 ≤ 255 ∧ True
      exact ⟨by omega,by omega,trivial⟩
    · rw [size]
      exact (positive (by unfold byteRange; omega) (by omega)).restrict (Scope.maximal _)

theorem countdown_loop (x : Values) (ok : byteRange x) :
    StmtWP [] loop (pc 0 0) [] x zero 0 := by
  let inv := fun (n : Nat) (c : Control) (ps : Permissions) (s : Values) =>
    c = pc 0 0 ∧ ps = [] ∧ byteRange s ∧ (s 0).toNat = n
  refine StmtWP.loop Nat.lt_wfRel.wf inv ?_ _ _ _ _ ⟨rfl,rfl,ok,rfl⟩
  rintro n _ _ s ⟨rfl,rfl,valid,rfl⟩ ih
  refine fork loop (ins rfl) (ins rfl) (ins rfl) (by decide) (ins rfl) rfl _ s valid ?_
  intro bound lt
  have back := ins (i := loop) (c := pc 2 1) (a := .jump (edge 0 0)) rfl
  exact back.jump ⟨[],.nil _,(ih _ lt _ _ _ ⟨rfl,rfl,bound,rfl⟩).restrict (Scope.maximal _)⟩

private def budget (x : Values) := 4 + 4 * (x 0).toNat

theorem countdown_call : ∀ x, byteRange x → Invoke self x zero (budget x) := by
  refine Invoke.recursive (measure (fun s : Values => (s 0).toNat)).wf (fun _ => self)
    id byteRange (fun _ => zero) budget ?_
  intro x ok ih
  have input : fits x 0 self.body.cfg.signature.inputs := ⟨ok.1,ok.2,trivial⟩
  refine StmtWP.invoke (loans := []) (i := self) (n := 4 * (x 0).toNat)
    (by decide) input rfl (replay_sound rfl) ?_
  let s := gather x self.body.cfg.signature.order
  have current : s 0 = x 0 := rfl
  refine fork self (ins rfl) (ins rfl) (ins rfl) (by decide) (ins rfl) rfl _ s
    ⟨ok.1,ok.2⟩ ?_
  intro bound lt
  let y := values (pred s) [.slot 0]
  have lower : (y 0).toNat < (x 0).toNat := lt
  have room : budget y ≤ 4 * (x 0).toNat := by unfold budget; omega
  have recCall := ih y lower bound
  have push := ins (i := self) (c := pc 2 1) (a := call) rfl
  refine push.call (callee := self) (view := none) rfl rfl room rfl trivial ((recCall.restrict (Scope.maximal _)).mono ?_)
  rintro r rfl
  refine ⟨⟨by decide,by decide,trivial⟩,rfl,edge 3 0 true,rfl,[],.nil _,?_⟩
  have pop := ins (i := self) (c := pc 3 0 true) (a := .ret [.slot 1]) rfl
  exact pop.ret (by decide) rfl

private def api : PublicSpec := {
  signature, requires := fun _ => True, ensures := fun _ => zero
  before := none
  after := none
  beforeFits := trivial, afterFits := trivial}

private theorem implements_zero {i : Image} {n : Nat} {s : Values}
    (p : Invoke i s zero n) : Invoke i s (api.contract.post s) n := by
  refine p.mono ?_
  rintro _ rfl
  exact ⟨⟨by decide,by decide,trivial⟩,rfl,trivial,rfl⟩

theorem recursive_spec [Model] : Satisfies self (typedBy api budget) := by
  refine typedBy_rule rfl ?_
  intro s ok
  exact implements_zero (countdown_call s ⟨ok.1.1,ok.1.2.1⟩)

theorem loop_spec [Model] : Satisfies loop (typedSpec api 4) := by
  refine typedBy_rule (budget := fun _ => 4) rfl ?_
  intro s ok
  refine implements_zero (StmtWP.invoke (i := loop) (loans := []) (n := 0) (by decide)
    ok.1 rfl (replay_sound rfl) ?_)
  exact countdown_loop _ ⟨ok.1.1,ok.1.2.1⟩

theorem recursive_terminates : Implements self.run api := by
  intro s pre
  have valid : byteRange s := ⟨pre.1.1,pre.1.2.1⟩
  have room : Room .empty (objectCost self.body.cfg.signature.owners + budget s) := by
    apply Room.mono (n := 1024) (by unfold Room; decide)
    change 0 + (4 + 4 * (s 0).toNat) ≤ 1024
    unfold byteRange at valid
    omega
  obtain ⟨r,execution,post⟩ := executeAt (api := api) (image := self)
    rfl (by decide) room pre (implements_zero (countdown_call s valid))
  exact ⟨r,execution.runs.returns,post⟩

theorem loop_terminates : Implements loop.run api := by
  intro s pre
  have inv := countdown_loop (gather s signature.order) ⟨pre.1.1,pre.1.2.1⟩
  have run := StmtWP.invoke (loans := []) (i := loop) (s := s) (n := 0)
    (by decide) pre.1 rfl (replay_sound rfl) inv
  obtain ⟨r,execution,post⟩ := executeAt (api := api) (image := loop) (n := 4)
    rfl (by decide) (by unfold Room; decide) pre (implements_zero run)
  exact ⟨r,execution.runs.returns,post⟩

run_meta Alaya.Language.audit [``recursive_spec, ``loop_spec, ``recursive_terminates, ``loop_terminates]

end SvrTest.ControlFlow
