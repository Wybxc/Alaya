import Svr.Audit
import Alaya.Spec.Unfold
import Svr.Proof.Bounds
import Alaya.Evidence.Acceptance
import Alaya.Program
import Svr.Proof.Composition
import Svr.Proof.Recursion

/-! Compatibility checks for the original imports. The two spellings
must denote the same types, algorithms and checked results. -/
namespace Svr.Migration
open Alaya

-- An export of a type alone does not restore these qualified names.
example : Svr.Evidence.Parameter.extension = Alaya.Evidence.Parameter.extension := rfl
example : Svr.Evidence.Binder.lower = Alaya.Evidence.Binder.lower := rfl
example : Svr.Evidence.Binding.lower = Alaya.Evidence.Binding.lower := rfl
example : Svr.Evidence.Head.apply = Alaya.Evidence.Head.apply := rfl
example : Svr.Evidence.Expression.header = Alaya.Evidence.Expression.header := rfl
example : Svr.Evidence.Expression.HoleFree = Alaya.Evidence.Expression.HoleFree := rfl
example : @Svr.Evidence.Ordered.inBounds = @Alaya.Evidence.Ordered.inBounds := rfl

example (d : Alaya.Proof.Certificate) (h : Svr.Evidence.Ordered d) :
    Svr.Evidence.InBounds d := Svr.Evidence.Ordered.inBounds h

example : Svr.Evidence.Expression.lets
    (Svr.Evidence.Expression.mk [] [Svr.Evidence.Binding.mk "p" none
      Svr.Evidence.Head.trans ["h₁", "h₂"]] "p") =
    [Alaya.Evidence.Binding.mk "p" none .trans ["h₁", "h₂"]] := rfl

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

example (p : A → Prop) (q : A → B → Prop) :
    Svr.Contract.mk p q = Alaya.Program.Contract.mk p q := rfl

example (c : Svr.Contract A B) (run : A → B → Prop) :
    Svr.Contract.Refines c run ↔ Alaya.Program.Contract.Refines c run := Iff.rfl

example (body : Svr.Script.Program A) (post : A → Prop)
    (k : A → Svr.Script.Program B) (done : B → Prop) :
    Script.wp (Script.bindAt body post k) done ↔
    Alaya.Program.wp (Alaya.Program.bindAt body post k) done := Iff.rfl

example (r : A → Prop) (h : ∃ a : A, r a) : Script.wp (Script.conclude r) r :=
  (Script.conclude_post r).mpr h

example (c : Svr.Contract A B) (b : A → Script.Program B) (ok : Script.Checks c b) :
    Alaya.Program.Contract.Valid c := Script.valid ok

run_meta Svr.audit [``Alaya.Program.Block.weakest, ``Alaya.Program.Contract.call_sound,
  ``Script.checks_iff, ``Script.wp_bind, ``Script.wp_bindAt, ``Script.replace_under, ``Script.recursive,
  ``Alaya.Program.Plan.Context.replace, ``Alaya.Program.insufficient_for_existence,
  ``Alaya.Program.byExistence]

run_meta Svr.audit [``Alaya.Proof.Acceptance.validated_iff,
  ``Alaya.Proof.Acceptance.validated_checked, ``Alaya.Evidence.validated_facts,
  ``Alaya.Evidence.compiled_replay, ``Alaya.Evidence.validated_replay]

end Svr.Migration
