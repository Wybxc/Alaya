import Svr.Proof.Capture
import Svr.Proof.Module

/-! Structural proofs with the recursive call at its use, under proof
binders and inside ordinary local functions and logical packages. -/
namespace CaptureBook
open Svr.Proofs

set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

run_meta do
  let input : Input := {basis := Standard.profile}
  let text := include_str "proofs/recursion/at_use.json"
  let result ← explicitBook input text `CaptureBook.Checked
  unless result.exports.length == 2 do throwError "unexpected structural exports"
  let _ ← explicitBook input (include_str "proofs/recursion/closure.json") `CaptureBook.Closure
  let _ ← explicitBook input (include_str "proofs/recursion/lemma.json") `CaptureBook.Local
  let _ ← explicitBook input (include_str "proofs/recursion/package.json") `CaptureBook.Package
  -- The branch has the right proof available. Check the written
  -- self call independently at both passes, before any proof search.
  let [p] := (← readBook (include_str "proofs/recursion/circular.json")).programs
    | throwError "expected a circular test"
  let .error planner := plan input p | throwError "planner accepted circular call"
  unless planner == "decreases: higher::reuse requires a recursive field of this branch" do
    throwError "unexpected planning error {planner}"
  let .error source := Intent.schedule (Intent.registry input p) p
    | throwError "requirement interpreter accepted circular call"
  unless source == "intent: recursive argument is not a field" do
    throwError "unexpected scheduling error {source}"

theorem reverse_reverse (A : Type) (xs : List A) : xs.reverse.reverse = xs :=
  Checked.reverse_reverse A xs

theorem closure (xs : List Int) (p : Prop) (hp : p) : p :=
  Closure.reuse xs p hp

theorem local_lemma (xs : List Int) (p : Prop) (hp : p) : p :=
  Local.reuse xs p hp

theorem package (A : Type) (xs : List A) (r : A → Prop) (h : ∃ x, r x) : ∃ x, r x :=
  Package.carry A xs r h

run_meta Svr.audit [``reverse_reverse, ``Checked.append_assoc.accounted, ``Checked.reverse_append.accounted,
  ``Checked.reverse_reverse.accounted, ``Checked.reverse_reverse.complete,
  ``closure, ``Closure.reuse.accounted, ``local_lemma, ``Local.reuse.accounted,
  ``package, ``Package.carry.accounted]
#print axioms reverse_reverse
#print axioms package

end CaptureBook
