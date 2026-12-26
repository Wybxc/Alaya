import Svr.Proof.Module

/-! Recheck the untrusted Rust evidence. The intended statements below
are fixed independently of both the Rust elaborator and the proof search. -/
namespace ProofBook
open Svr.Proofs Alaya.Examples.Expressions

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

run_meta do
  let .ok book := (Lean.Json.parse (include_str "proofs/fundamentals/program.json")).bind Codec.book
    | throwError "invalid proof book"
  let [goal] := book.programs.filter (·.law.id == "fundamentals::append_assoc")
    | throwError "expected an independent proof of append associativity"
  let .ok upstream := lookupRule environment "List.append_assoc"
    | throwError "missing upstream baseline"
  unless goal.law.statement == upstream.statement && goal.law.params == upstream.params do
    throwError "different mathematical target"
  let .ok tree := plan {basis := Standard.profile} goal | throwError "induction failed"
  unless tree.assembly.dependencies.contains "List.induction" do throwError "no list induction"
  for id in [upstream.id, "unrelated::renamed"] do
    let e := Standard.profile.env
    let injected := {Standard.profile with env := {e with rules := {upstream with id} :: e.rules}}
    let .error reason := plan {basis := injected} goal | throwError "target rule accepted"
    unless reason == s!"link: direct goal alias {id}" do throwError "{reason}"

run_meta do
  let _ ← fromWire {basis := Standard.profile}
    (include_str "proofs/fundamentals/program.json")
    (include_str "proofs/fundamentals/evidence.json")
    `ProofBook.Checked

theorem append_assoc (A : Type) (xs ys zs : List A) :
    List.append (List.append xs ys) zs = List.append xs (List.append ys zs) :=
  Checked.append_assoc A xs ys zs

theorem reverse_reverse (A : Type) (xs : List A) : xs.reverse.reverse = xs :=
  Checked.reverse_reverse A xs

theorem filter_length_le (A : Type) (keep : A → Bool) (xs : List A) :
    Nat.le (xs.filter keep).length xs.length :=
  Checked.filter_length_le A keep xs

theorem eval_subst (e : Expr) (s : Nat → Expr) (env : Nat → Int) :
    (e.subst s).eval env = e.eval (fun i => (s i).eval env) :=
  Checked.eval_subst e s env

theorem two_steps (n : Int) : ∃ r : Int, n + 1 < r :=
  Checked.two_steps n

theorem no_preferred_witness (n : Int) : ∃ a : Int, n < a ∧ a ≠ n + 1 :=
  ⟨n + 2, by omega⟩

theorem bad_assertion : ¬ (∀ x y : Int, x ≤ y → x < y) :=
  fun h => Int.lt_irrefl 0 (h 0 0 (Int.le_refl 0))

theorem bad_else : ∃ (test : Prop) (x bound : Int), (test → x ≤ bound) ∧ ¬ test ∧ ¬ x ≤ bound :=
  ⟨False, 1, 0, False.elim, id, by decide⟩

run_meta Svr.audit [``append_assoc, ``reverse_reverse, ``filter_length_le, ``eval_subst, ``two_steps]
#print axioms append_assoc
#print axioms eval_subst
#print axioms Checked.two_steps.complete
#print axioms Checked.two_steps.accounted

end ProofBook
