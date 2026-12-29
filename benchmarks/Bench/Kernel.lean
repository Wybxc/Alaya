import Bench.Registration
import Lean

/-! Measure kernel conversion separately from native registration.
Run `lake build registrationBench` first, then `lake env lean Bench/Kernel.lean`.
Each conversion checks the computed library size against an independent numeral. -/

open Lean

def Bench.bareCount (n : Nat) := Bench.bare 0 ⟨[]⟩ n
def Bench.indexedCount (n : Nat) := Bench.indexed 0 Bench.empty n

def Bench.localCount (n : Nat) := Bench.bySupport 0 Bench.empty n

set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  IO.println "method,definitions,microseconds,heartbeats"
  for n in [4, 8, 16, 32, 64] do
    for method in [``Bench.bareCount, ``Bench.indexedCount, ``Bench.localCount] do
      let expected := mkNatLit n
      let actual := mkApp (mkConst method) expected
      let start ← IO.monoNanosNow
      let before ← IO.getNumHeartbeats
      let .ok true := Kernel.isDefEq env {} actual expected
        | throwError "conversion failed for {method}, n = {n}"
      let after ← IO.getNumHeartbeats
      let stop ← IO.monoNanosNow
      IO.println s!"{method},{n},{(stop - start) / 1000},{after - before}"
