import Alaya.Language.Checking.Module

/-! Standalone structural derivations with no search or previously
registered target. The private reverse-append helper is proved here. -/
namespace StructuralBook
open Alaya.Language Alaya.Examples.Expressions

set_option maxRecDepth 32768
set_option maxHeartbeats 40000000

run_meta do
  let .ok book := (Lean.Json.parse (include_str "../../target/alaya/books/structural.json")).bind Codec.book
    | throwError "invalid proof book"
  let [goal] := book.programs.filter (·.law.id == "structural::append_assoc")
    | throwError "expected an independent proof of append associativity"
  let .ok upstream := lookupRule environment "List.append_assoc"
    | throwError "missing upstream baseline"
  unless goal.law.statement == upstream.statement && goal.law.params == upstream.params do
    throwError "different mathematical target"
  let .ok tree := plan {basis := Standard.profile} goal | throwError "induction failed"
  unless tree.dependencies.contains "List.induction" do throwError "no list induction"
  for id in [upstream.id, "unrelated::renamed"] do
    let e := Standard.profile.env
    let injected := {Standard.profile with env := {e with rules := {upstream with id} :: e.rules}}
    let .error reason := plan {basis := injected} goal | throwError "target rule accepted"
    unless reason == s!"link: direct goal alias {id}" do throwError "{reason}"

run_meta do
  let _ ← explicitBook {basis := Standard.profile}
    (include_str "../../target/alaya/books/structural.json") `StructuralBook.Checked

theorem append_assoc (A : Type) (xs ys zs : List A) :
    List.append (List.append xs ys) zs = List.append xs (List.append ys zs) :=
  Checked.append_assoc A xs ys zs

theorem reverse_append (A : Type) (xs ys : List A) :
    (List.append xs ys).reverse = List.append ys.reverse xs.reverse :=
  Checked.reverse_append A xs ys

theorem reverse_reverse (A : Type) (xs : List A) : xs.reverse.reverse = xs :=
  Checked.reverse_reverse A xs

run_meta Alaya.Language.audit [``append_assoc, ``reverse_append, ``reverse_reverse,
  ``Checked.append_assoc.accounted, ``Checked.reverse_append.accounted,
  ``Checked.reverse_reverse.accounted, ``Checked.reverse_reverse.complete]

end StructuralBook
