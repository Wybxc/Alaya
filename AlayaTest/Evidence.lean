import Alaya.Evidence
import Alaya.Library.Proof
import AlayaTest.Audit

namespace AlayaTest.Evidence
open Alaya Alaya.Proof Alaya.Evidence

private def goal : Claim :=
  {name := "copy", target := all .prop (binary "Imp" (.var 0) (.var 0))}

private def copy : Proof.Certificate :=
  ⟨#[⟨0, .variableOf .prop⟩, ⟨1, .assumption (.var 0)⟩],
    #[⟨2, .hyp 0⟩, ⟨1, .intro 0⟩, ⟨0, .intro 1⟩], 2⟩

private def named : Expression :=
  ⟨[⟨"p", none, .arbitrary .prop⟩, ⟨"assume", some "p", .assume (.var 0)⟩],
    [⟨"h", some "assume", .premise 0, []⟩, ⟨"imp", some "p", .introduce, ["h"]⟩,
      ⟨"all", none, .introduce, ["imp"]⟩], "all"⟩

example : elaborate named = .ok copy := by rfl
example : elaborate (quoteProof copy) = .ok copy := by rfl

private def single (head : Head) (children : List String := []) : Expression :=
  ⟨[], [⟨"a", none, head, children⟩], "a"⟩

#guard (elaborate (single (.hole none))).isOk == false
#guard (elaborate (single (.localFact "not in scope"))).isOk == false
#guard (elaborate (single .symm ["missing"])).isOk == false
#guard (elaborate (single .trans ["a"])).isOk == false
#guard (elaborate {named with lets := named.lets ++ named.lets}).isOk == false

-- Resolution can produce an invalid derivation. Keep the intended
-- judgment fixed and demand rejection from the independent validator.
private def reject (c : Claim) (e : Expression) (phase : String) : Lean.MetaM Unit := do
  let .ok d := elaborate e | throwError "test did not reach the validator"
  let .error err ← validate Catalog.standard c d | throwError "accepted invalid evidence"
  unless err.phase == phase do throwError "unexpected error {repr err}"

run_meta do
  let .ok d := elaborate (quoteProof copy) | throwError "lost a binder"
  let .ok decl ← validate Catalog.standard goal d `AlayaTest.Evidence.checked
    | throwError "could not replay the quoted proof"
  Lean.addDecl decl
  reject goal {named with result := "h"} "conclusion"
  reject goal (single .symm ["a"]) "step"
  let truth : Claim := {name := "truth", target := .const "True"}
  let fact := single (.rule "True.intro" [])
  reject truth fact "step"
  let .ok cert := elaborate fact | throwError "missing explicit rule"
  let .ok _ ← validate Catalog.standard {truth with allowed := ["True.intro"]} cert
    | throwError "authorized fact did not replay"

-- The case analysis in roundtrip_head ranges over the entire inference
-- datatype. Adding an operation requires updating the inverse too.
run_meta AlayaTest.audit [``checked, ``holeFree, ``roundtrip_head, ``quote_exact, ``relative_complete,
  ``same_validator, ``Ordered.inBounds, ``compile_ordered, ``compiled_complete]
#print axioms checked
#print axioms compiled_complete

end AlayaTest.Evidence
