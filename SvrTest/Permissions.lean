import LifetimeLogic

/-! Check the state machine independently of Rust and the proof checker. -/
open LifetimeLogic Permissions

namespace SvrTest.Permissions

private def children : Except String Permissions := do
  let ps ← grant [] (.input 1) 1 none 0 2 true
  let ps ← grant ps (.loan 0) 2 (some 1) 0 1 true
  let ps ← grant ps (.loan 1) 3 (some 1) 1 1 false
  grant ps (.loan 2) 4 (some 2) 0 1 true

example : (children >>= (release · 0)) = .error "return with a live child" := rfl
example : (children >>= (access · (some 2) 0 1)) = .error "access to a suspended place" := rfl
example : (children >>= (access · (some 3) 0 1)) = .error "loan for _3 is not activated" := rfl
example : (children >>= (read · (some 1) 1 1)) = .ok (some (.input 1), ⟨1,1⟩) := rfl
example : (children >>= (access · (some 1) 1 1)) = .error "access to a suspended place" := rfl
example : (do
    let ps ← activate (← children) 1
    read ps (some 1) 1 1) = .error "access to a suspended place" := rfl

-- A pair of simultaneous end events need not be ordered by loan number.
example : (do
    let ps ← activate (← children) 1
    let ps ← expire ps [0, 2]
    let (_, left) ← access ps (some 1) 0 1
    let (_, right) ← access ps (some 3) 0 1
    pure (left, right)) = .ok (⟨0,1⟩, ⟨1,1⟩) := rfl

private def sealedField : Except String Permissions := do
  let ps ← grant [] (.input 1) 1 none 0 2 true
  grant ps (.projection 2) 2 (some 1) 1 1 false

example : (sealedField >>= (access · (some 2) 0 1)) =
    .error "loan for _2 is not activated" := rfl
example : (do
    let ps ← recover (← sealedField) 2 3
    access ps (some 3) 0 1) = .ok (some (.projection 2), ⟨1,1⟩) := rfl
example : (do
    let ps ← recover (← sealedField) 2 3
    recover ps 2 4) = .error "unknown sealed projection" := rfl

end SvrTest.Permissions
