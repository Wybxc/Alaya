import Alaya.Language.Checking.Account

/-! Reach the kernel with proofs for genuinely provable programs.
The variants in the first group share the same public mathematical statement. -/
namespace AlayaTest.Language.AccountTest
open Alaya Alaya.Language Alaya.Proof Lean

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def site : Site := ⟨7, 5⟩
private def d : Law := {
  id := "account_test::from_two", args := [("p", .prop), ("q", .prop)]
  requires := [("hp", .var 1), ("hq", .var 0)], ensures := .var 0 }

private def endProof : Code := .ret ⟨8,5⟩ none ⟨"assumption", some ["hq"], [], false⟩
private def program (expression : Raw) (s := site) (hint : Hint := {}) : Program :=
  ⟨site, d, .letE ⟨6,5⟩ expression (.establish s "chosen" (.var 0) hint endProof)⟩

private def author := program (.var 1)
private def input : Input := {basis := Standard.profile}

private def assumption (o : Obligation) : Answer :=
  let idx := o.claim.context.hypotheses.findIdx (· == o.claim.target)
  ⟨o.path, {steps := #[⟨0, .hyp idx⟩], conclusion := 0}⟩

private def compare (candidate : Program) (out : Name) (matchesAuthor : Bool)
    (expected : Program := author) : MetaM Unit := do
  let .ok t := plan input candidate | throwError "failed to plan positive control"
  unless t.claim.target == d.statement do throwError "wrong theorem"
  let r := Intent.registry input candidate
  let .ok ordered := Intent.align r candidate t.jobs | throwError "wrong positive schedule"
  let _ ← t.check Standard.profile.env (t.jobs.toList.map assumption) out
  -- Check the candidate against itself. Leave its declaration name free
  -- for the independent comparison, to exclude duplicate-name errors.
  let .ok _ ← accountability Standard.profile.env.baseName r candidate t.claim ordered out
    | throwError "a legitimate proof program failed"
  let original := Intent.registry input expected
  let result ← accountability Standard.profile.env.baseName original expected t.claim ordered out
  if matchesAuthor then
    let .ok verified := result | throwError "exact proof failed"
    setEnv verified
  else
    let .error e := result | throwError "changed program passed the kernel"
    unless e.endsWith "(mismatched obligation)" do throwError "wrong rejection {e}"
    if let .ok _ := Intent.align original expected t.jobs then throwError "diagnostics failed"

run_meta do
  compare ⟨site, d, endProof⟩ `AlayaTest.Language.AccountTest.dropped false
  compare (program (.var 0)) `AlayaTest.Language.AccountTest.changed false
  compare (program (.var 1) ⟨9,1⟩) `AlayaTest.Language.AccountTest.relocated false
  compare (program (.var 1) site ⟨"assumption", none, [], false⟩) `AlayaTest.Language.AccountTest.strategy false
  compare (program (.var 1) site ⟨"auto", some ["hp"], [], false⟩) `AlayaTest.Language.AccountTest.permission false
  let evidence : Alaya.Evidence.Expression := ⟨[], [⟨"h",none,.localFact "hp",[]⟩], "h"⟩
  compare (program (.var 1) site {proofs := [evidence]}) `AlayaTest.Language.AccountTest.pinned false
  let duplicate := program (.var 1) site {proofs := [evidence, evidence]}
  unless (plan input duplicate).toOption.isNone do throwError "discarded a second expression"
  unless (Intent.schedule (Intent.registry input duplicate) duplicate).toOption.isNone do
    throwError "intent discarded a second expression"
  let relabelled := {author with law := {d with requires := [("left", .var 1), ("hq", .var 0)]}}
  compare relabelled `AlayaTest.Language.AccountTest.relabelled false
  -- Both hypotheses have type Prop. Reverse their public names and
  -- repair the hint so the candidate proof still succeeds by itself.
  let swapped := {d with requires := [("hq", .var 1), ("hp", .var 0)]}
  let last := Code.ret ⟨8,5⟩ none ⟨"assumption", some ["hp"], [], false⟩
  let other := Program.mk site swapped (.letE ⟨6,5⟩ (.var 1)
    (.establish site "chosen" (.var 0) {} last))
  compare other `AlayaTest.Language.AccountTest.swapped false
  let masked := {author with code := .restrict site ["hp", "hq"] author.code}
  compare masked `AlayaTest.Language.AccountTest.narrow true masked
  compare author `AlayaTest.Language.AccountTest.widened false masked
  let restored := {author with code := .restrict site ["hp"] (.restrict site ["hq"] author.code)}
  unless (plan input restored).toOption.isNone do throwError "restored hidden premise"
  unless (Intent.schedule (Intent.registry input restored) restored).toOption.isNone do
    throwError "intent restored hidden premise"
  compare author `AlayaTest.Language.AccountTest.original true

theorem same_type (p q : Prop) (hp : p) (hq : q) : q ∧ q ∧ q :=
  ⟨dropped p q hp hq, changed p q hp hq, original p q hp hq⟩

run_meta Alaya.Language.audit [``original.accounted, ``same_type]

private def traversal (slot : Nat) (complete : Bool) : Program :=
  let ty := RawTy.con "List" [.con "Nat"]
  let law : Law := {
    id := "probe::traverse", args := [("xs", ty)], decreases := some 0
    ensures := equality ty (.var 0) (.var 0)}
  let finish := Code.ret site none {}
  let step := Code.invoke site "" ⟨law.id, [], [.var slot]⟩ {} finish
  let arms := [("Cons", 2, "", step)]
  ⟨site, law, .eliminate site (.value (.var 0))
    (if complete then ("Nil", 0, "", finish) :: arms else arms)⟩

private def reflAnswer (o : Obligation) : Except String Answer := do
  let (_, x, _) ← equation o.claim.target
  return ⟨o.path, {steps := #[⟨0, .refl x⟩], conclusion := 0}⟩

-- Bypass plan generation on the corrupted *input* and try to install
-- the genuine, checked proof for the correct program under its name.
run_meta do
  let p := traversal 0 true
  let r := Intent.registry input p
  let .ok t := plan input p | throwError "missing structural plan"
  let .ok jobs := Intent.align r p t.jobs | throwError "bad structural intent"
  let .ok answers := t.jobs.toList.mapM reflAnswer | throwError "non-reflexive goal"
  let out := `AlayaTest.Language.AccountTest.traversed
  let lib := Standard.profile.env.baseName
  let _ ← t.check Standard.profile.env answers out
  let .ok _ ← accountability lib r p t.claim jobs out | throwError "positive traversal failed"
  for (bad, error) in [(traversal 2 true, "intent: recursive argument is not a field"),
                       (traversal 0 false, "intent: missing or repeated branch")] do
    let .error msg := Intent.schedule r bad | throwError "bad traversal was scheduled"
    unless msg == error do throwError "wrong failure {msg}"
    let .error failure ← accountability lib r bad t.claim jobs out
      | throwError "kernel accepted an unrelated traversal"
    unless failure.endsWith "(mismatched obligation)" do throwError "{failure}"

-- The same two true edges and public statement cannot be presented as
-- a checked calculation under a table that gives them a different join.
private def mixed : Program :=
  let int := RawTy.con "Int"
  let le := Calculation.row [] "Int.le" (.var 2) (.var 1)
  let lt := Calculation.row [] "Int.lt" (.var 1) (.var 0)
  let law : Law := {
    id := "probe::mixed", args := [("p", .prop), ("a", int), ("b", int), ("c", int)],
    requires := [("ab", le), ("bc", lt)],
    ensures := Calculation.row [] "Int.lt" (.var 2) (.var 0)}
  ⟨site, law, .calc site [(site, le, {}), (site, lt, {})]⟩

run_meta do
  let r := Intent.registry input mixed
  let .ok t := plan input mixed | throwError "no mixed calculation"
  let .ok jobs := Intent.align r mixed t.jobs | throwError "different mixed schedule"
  let out := `AlayaTest.Language.AccountTest.mixedResult
  let lib := Standard.profile.env.baseName
  let _ ← t.check Standard.profile.env (t.jobs.toList.map assumption) out
  let .ok _ ← accountability lib r mixed t.claim jobs out | throwError "missing positive result"
  let join : CompositionRule := ⟨"Int.le", "Int.lt", "Int.lt", "Int.lt_of_le_of_lt"⟩
  for table in [[], [join, join], [{join with result := "Int.le"}],
      [{join with left := "Int.lt", right := "Int.le"}]] do
    let bad := {input with basis.composition := table}
    unless (plan bad mixed).toOption.isNone do throwError "invalid mixed calculation planned"
    let changed := Intent.registry bad mixed
    unless (Intent.schedule changed mixed).toOption.isNone do
      throwError "invalid mixed calculation scheduled"
    let .error reason ← accountability lib changed mixed t.claim jobs out
      | throwError "kernel accepted a different composition table"
    unless reason.endsWith "(mismatched obligation)" do throwError "{reason}"
  let bad := {input with basis.composition := [{join with rule := "Int.le_trans"}]}
  let .error reason := plan bad mixed | throwError "wrong specialized theorem"
  unless reason == "calc: incompatible composition theorem Int.le_trans" do throwError "{reason}"

-- Keep the same successful proof and jobs, then change only the
-- available joins or the author's syntax. Neither alteration can
-- reuse the old accounting proof.
private def endpoints (args : List RawTy) : Program :=
  let int := RawTy.con "Int"
  let ax := Calculation.row [int] "Eq" (.var 3) (.var 2)
  let xy := Calculation.row [] "Int.lt" (.var 2) (.var 1)
  let yd := Calculation.row [int] "Eq" (.var 1) (.var 0)
  let first := Calculation.row args "Eq" (.var 3) (.var 2)
  let law : Law := {
    id := "probe::endpoints", args := [("a", int), ("x", int), ("y", int), ("d", int)],
    requires := [("ax", ax), ("xy", xy), ("yd", yd)],
    ensures := Calculation.row [] "Int.lt" (.var 3) (.var 0)}
  ⟨site, law, .calc site [(site, first, {}), (site, xy, {}), (site, yd, {})]⟩

run_meta do
  let p := endpoints [.con "Int"]
  let r := Intent.registry input p
  let .ok t := plan input p | throwError "no endpoint calculation"
  let .ok jobs := Intent.align r p t.jobs | throwError "different endpoint schedule"
  let out := `AlayaTest.Language.AccountTest.endpointResult
  let lib := Standard.profile.env.baseName
  let _ ← t.check Standard.profile.env (t.jobs.toList.map assumption) out
  let .ok _ ← accountability lib r p t.claim jobs out | throwError "missing transport result"
  for (basis, q) in [
      ({input with basis.composition := [⟨"Eq", "Int.lt", "Int.lt", "Int.lt_trans"⟩]}, p),
      ({input with basis.composition := [⟨"Int.lt", "Eq", "Int.lt", "Int.lt_trans"⟩]}, p),
      (input, endpoints []), (input, endpoints [.con "Int", .con "Int"])] do
    unless (plan basis q).toOption.isNone do throwError "invalid endpoint calculation planned"
    let changed := Intent.registry basis q
    unless (Intent.schedule changed q).toOption.isNone do
      throwError "invalid endpoint calculation scheduled"
    let .error reason ← accountability lib changed q t.claim jobs out
      | throwError "kernel accepted changed endpoint calculation"
    unless reason.endsWith "(mismatched obligation)" do throwError "{reason}"

end AlayaTest.Language.AccountTest
