import Svr.Audit
import Alaya.Spec.Unfold
import Svr.Proof.Bounds

/-! Compatibility checks for the original imports. The two spellings
must denote the same types, algorithms and checked results. -/
namespace Svr.Migration
open Alaya

example (e : Svr.Evidence.Expression) :
    Svr.Evidence.elaborate e = Alaya.Evidence.elaborate e := rfl

example (d : Proof.Certificate) :
    Svr.Evidence.quoteProof d = Alaya.Evidence.quoteProof d := rfl

example (d : Proof.Certificate) (h : Svr.Evidence.InBounds d) :
    Svr.Evidence.elaborate (Svr.Evidence.quoteProof d) = .ok d :=
  Svr.Evidence.quote_exact d h

run_meta Svr.audit [``Library.unfoldCall_sound, ``Alaya.Evidence.roundtrip_head,
  ``Alaya.Evidence.quote_exact, ``Alaya.Evidence.relative_complete,
  ``Alaya.Evidence.same_validator, ``Alaya.Evidence.compile_ordered,
  ``Alaya.Evidence.compiled_complete]
#print axioms Alaya.Library.unfoldCall_sound
#print axioms Alaya.Evidence.compiled_complete

end Svr.Migration
