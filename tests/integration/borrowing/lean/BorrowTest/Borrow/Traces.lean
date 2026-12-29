import BorrowTest.Borrow.Observation

/-! Concrete tests carry exact success or diagnostic equations. -/
namespace BorrowTest.Borrow.Traces

def k : Region := ⟨7, 2⟩
def outer := LifetimeLogic.Name.field k 0
def inner := LifetimeLogic.Name.field k 1
def start := loan k (4, 8) .right

def trace : State → List (Name × Action) → Except Fault State
  | s, [] => .ok s
  | s, (γ,a) :: rest => do trace (← step s γ a) rest

def query (actions : List (Name × Action)) (γ : Name) : Except Fault Snapshot := do
  readFinal (← trace start actions) γ

def nested : List (Name × Action) := [(outer, .reborrow), (inner, .write 17)]
def pop := nested ++ [(inner, .release)]
def done := pop ++ [(outer, .write 9), (outer, .release)]

theorem early : query nested inner = .error .unresolved := rfl
theorem early_parent : query pop (.pair k) = .error .unresolved := rfl
theorem parent_suspended : trace start (nested ++ [(outer, .write 20)]) = .error .suspended := rfl
theorem out_of_order : trace start (nested ++ [(outer, .release)]) = .error .suspended := rfl
theorem no_child_reuse : trace start (pop ++ [(inner, .release)]) = .error .suspended := rfl
theorem no_double_return : trace start (done ++ [(outer, .release)]) = .error .alreadyReturned := rfl
theorem foreign_generation :
    step start (.field ⟨7, 1⟩ 0) .release = .error .suspended := rfl
theorem too_large : step start outer (.write 2147483648) = .error .overflow := rfl
theorem nested_retained : query done inner = .ok (.scalar 17) := rfl
theorem outer_retained : query done outer = .ok (.scalar 9) := rfl
theorem pair_returned : query done (.pair k) = .ok (.pair (4, 9)) := rfl

run_meta Alaya.Language.audit [``early, ``early_parent, ``parent_suspended, ``out_of_order,
  ``no_child_reuse, ``no_double_return, ``foreign_generation, ``too_large,
  ``nested_retained, ``outer_retained, ``pair_returned]

end BorrowTest.Borrow.Traces
