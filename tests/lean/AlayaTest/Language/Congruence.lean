import Alaya.Language.Metatheory.Elaboration.Congruence

namespace AlayaTest.Language.Congruence
open Alaya Alaya.Language Alaya.Language.Congruence

/-- Even two reasons proving the same equality occupy different slots. -/
private def repeated (ids : List Nat) : Option (List Nat) :=
  let call := fun t => Raw.app (.app (.var 2) t) t
  let reasons := ids.map fun i => Reason.mk (.var 1) (.var 0) i
  (recover (call (.var 1)) (call (.var 0)) reasons).map fun t => t.reasons.map Reason.evidence

example : repeated [7, 3] = some [7, 3] := by decide
example : repeated [7] = none := by decide
example : repeated [7, 3, 7] = none := by decide

end AlayaTest.Language.Congruence
