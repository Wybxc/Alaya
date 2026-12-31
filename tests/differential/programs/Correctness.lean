import Svr.Verification.Check
import Svr.DependencyAudit

/-! Inspect the result of a public Cargo build. The same function can
return on some inputs and keep executing on others. -/
namespace CorrectnessChecks
open Svr.Semantics Svr.Logic Svr.Logic.Spatial Svr.Spec

set_option maxHeartbeats 120000000
set_option maxRecDepth 16384

#alaya_program "../../../examples/target/alaya/contracts/correctness/example.json"

example : checked.«correctness::wait_for».spec.mode = Correctness.partial := rfl
example : checked.«correctness::count».spec.mode = Correctness.total := rfl
example : checked.«correctness::main».spec.mode = Correctness.total := rfl

#guard checked.«correctness::wait_for».run 500 (ofFields [3,4]) == .returned (ofFields [3])
#guard checked.«correctness::wait_for».run 500 (ofFields [4,3]) == .timeout
#guard checked.«correctness::count».run 0 (ofFields [3]) == .timeout
#guard checked.«correctness::count».run 500 (ofFields [3]) == .returned (ofFields [3])

-- On unwind the private result slots are padded, but the caller's
-- actual destination retains both original values.
#guard checked.«correctness::bounds».run 500 (ofFields [0,0]) == .returned (ofFields [0,0,0])
#guard checked.«correctness::bounds».run 500 (ofFields [9,2]) == .returned (ofFields [1,0,0])
#guard checked.«correctness::install».run 500 (ofFields [4,7,2,9]) == .returned (ofFields [0,2,9])
#guard checked.«correctness::install».run 500 (ofFields [4,7,9,2]) == .returned (ofFields [1,4,7])

theorem wait_no_fault (s : Values) (pre : checked.«correctness::wait_for».spec.contract.pre s)
    (fuel : Nat) : checked.«correctness::wait_for».run fuel s ≠ .fault := by
  rcases checked.«correctness::wait_for».runSafe s pre fuel with h | ⟨r,h,_⟩ <;>
    change checked.«correctness::wait_for».image.run fuel s ≠ .fault <;> rw [h] <;> simp

theorem wait_correct (s r : Values) (pre : checked.«correctness::wait_for».spec.contract.pre s)
    (fuel : Nat) (ret : checked.«correctness::wait_for».run fuel s = .returned r) :
    Execution checked.«correctness::wait_for».image s r ∧
      checked.«correctness::wait_for».spec.contract.post s r := by
  change checked.«correctness::wait_for».image.run fuel s = .returned r at ret
  rcases checked.«correctness::wait_for».runSafe s pre fuel with h | ⟨v,h,exec,post⟩
  · rw [ret] at h; contradiction
  · cases Result.returned.inj (h.symm.trans ret)
    exact ⟨exec,post⟩

run_meta do
  let env ← Lean.getEnv
  let wait := (``checked.«correctness::wait_for».spec).getPrefix
  for extra in [`total,`valid,`implements,`implementsBytes,`view] do
    if env.contains (wait ++ extra) then
      throwError "partial proof exported {extra}"
  Svr.DependencyAudit.check [``wait_no_fault, ``wait_correct, ``checked.«correctness::wait_for».runBytesSafe]
    [``checked.«correctness::wait_for».safe, ``Scope.coinduct, ``Svr.VC.Proves.loop,
     ``Safe.runIn, ``Noel.adequacy] [``total, ``Total.result]
  Alaya.Language.audit [``wait_no_fault, ``wait_correct, ``checked.«correctness::count».implements,
    ``checked.«correctness::count».total, ``checked.«correctness::main».valid,
    ``checked.«correctness::bounds».total, ``checked.«correctness::install».total]

end CorrectnessChecks
