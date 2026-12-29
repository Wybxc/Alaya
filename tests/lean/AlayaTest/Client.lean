import Alaya.Proof.Replay
import AlayaTest.Math.Arithmetic
import AlayaTest.Support

/-! An example client chooses proposals and schedules unrelated requests. -/

namespace AlayaTest.Client
open Alaya AlayaTest.Math

def facts := [validTrue, addZeroFact]
def targets : List Raw := [Inputs.addZero, .const "True"]

def propose : Raw → Option Certificate
  | .app (.const "Forall" [ty]) _ =>
    if ty == Laws.Math.Inputs.N then some (.useFact "Nat.add_zero") else none
  | .const "True" [] => some (.useFact "True.intro")
  | _ => none

def verify (target : Raw) :=
  (propose target).map (replay facts target)

#guard targets.all (fun t => ((verify t).bind Except.toOption).isSome)
#guard (verify (.const "Nat.zero")).isNone
#guard matchesError (replay facts Inputs.addZero (.useFact "True.intro")) .targetMismatch
#guard matchesError (replay facts (Laws.Math.Inputs.all Laws.Math.Inputs.N (.const "True"))
  (.useFact "Nat.add_zero")) .targetMismatch
#guard matchesError (replay facts (.const "Nat.zero") (.useFact "True.intro"))
  (.mismatch .prop Laws.Math.Inputs.N)

end AlayaTest.Client
