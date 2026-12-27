import Alaya.Language.Metatheory.Editing.Frames

/-! Replacing a proof in one branch of an eliminator. The caller
chooses the slot by fixing both adjacent lists of arms and the full
pattern. Existing coverage, sibling proofs, constructor fields and
the allowed recursive calls are preserved. -/
namespace Alaya.Language.Intent
open Alaya

variable (s : CaseScope) (visit : Walk) (left right : Arms) (label : String)
  (arity : Nat) (name : String)

/-- Factor the actual traversal of a nonempty list at any position.
The premises of the covering rule precede all branches. -/
theorem CaseScope.read_split (body : Code) (jobs : List Requirement) :
    s.read visit (left ++ (label, arity, name, body) :: right) = .ok jobs ↔
    ∃ before selected after,
      left.mapM (s.arm visit) = .ok before ∧
      s.arm visit (label, arity, name, body) = .ok selected ∧
      right.mapM (s.arm visit) = .ok after ∧
      jobs = (s.required ++ before.flatten) ++ selected ++ after.flatten := by
  unfold read
  rw [List.mapM_append, List.mapM_cons]
  cases first : left.mapM (s.arm visit) with
  | error e => simp [bind, Except.bind]
  | ok xs =>
    cases middle : s.arm visit (label, arity, name, body) with
    | error e => simp [bind, Except.bind]
    | ok ys =>
      cases last : right.mapM (s.arm visit) with
      | error e => simp [bind, Except.bind]
      | ok zs =>
        simp [bind, Except.bind, pure, Except.pure, List.append_assoc, eq_comm]

namespace Frame

/-- A reader for just the selected body. It opens exactly the case
scope of the surrounding eliminator, including the local pattern. -/
def armAt (prepare : Except String CaseScope) (visit : Walk)
    (label : String) (arity : Nat) (name : String) : Reader Code := fun body => do
  (← prepare).arm visit (label, arity, name, body)

theorem siblings (prepare : Except String CaseScope) :
    Frame (fun arms => do (← prepare).read visit arms)
      (fun body => left ++ (label, arity, name, body) :: right)
      (armAt prepare visit label arity name) := by
  cases prepare with
  | error e =>
    intro old jobs ok
    contradiction
  | ok plan =>
    intro old jobs ok
    obtain ⟨xs, ys, zs, first, mid, last, rfl⟩ :=
      (plan.read_split visit left right label arity name old jobs).mp ok
    refine ⟨plan.required ++ xs.flatten, ys, zs.flatten, mid, rfl, ?_⟩
    intro new replacement changed
    exact (plan.read_split visit left right label arity name new _).mpr
      ⟨xs, replacement, zs, first, changed, last, rfl⟩

variable (r : Registry) (fuel : Nat) (g : Context) (kind : Option Law)
  (site : Site) (mode : Split)

def insert (left right : Arms) (label : String) (arity : Nat) (name : String)
    (site : Site) (mode : Split) (body : Code) : Code :=
  .eliminate site mode (left ++ (label, arity, name, body) :: right)

def labels (left right : Arms) (label : String) :=
  left.map Prod.fst ++ label :: right.map Prod.fst

/-- No successful coverage check is assumed. The old outer reading
must already have passed it. Editing a body cannot change the labels,
the arity, the branch binder or any other branch. -/
theorem branch :
    Frame (walk r (fuel + 1) g kind)
      (insert left right label arity name site mode)
      (armAt (caseScope r g kind site mode (labels left right label))
        (walk r fuel) label arity name) := by
  let prepare := caseScope r g kind site mode (labels left right label)
  have shape (body) :
      walk r (fuel + 1) g kind (insert left right label arity name site mode body) =
        (do (← prepare).read (walk r fuel) (left ++ (label, arity, name, body) :: right)) := by
    rw [insert, walk]
    simp only [List.map_append, List.map_cons, labels, prepare]
  intro old jobs ok
  rw [shape] at ok
  obtain ⟨a,b,c,prior,split,edit⟩ :=
    siblings (walk r fuel) left right label arity name prepare old jobs ok
  refine ⟨a,b,c,prior,split,?_⟩
  intro new replacement read
  rw [shape]
  exact edit new replacement read

/-- Expose the input to an inner frame once the selected pattern has
been opened. This step never receives a branch body to inspect. -/
theorem opened {prepare : Except String CaseScope} {child : Context}
    (ready : prepare = .ok s) (selected : s.child label arity name = .ok child) :
    Frame (armAt prepare visit label arity name) id (visit child none) := by
  apply same
  intro x
  simp [armAt, CaseScope.arm, ready, selected, bind, Except.bind]

/-- The structural call interface is fixed by the original telescope
and scrutinee. Only the chosen arm changes. -/
theorem structural (d : Law) (i j : Nat)
    (key : d.decreases = some i) (subject : i + j + 1 == d.args.length) :
    Frame (enter (walk r (fuel + 1)) g d)
      (insert left right label arity name site (.value (.var j)))
      (armAt (caseScope r {g with recursive := none} (some d) site (.value (.var j))
        (labels left right label)) (walk r fuel) label arity name) := by
  have shape (body) :
      enter (walk r (fuel + 1)) g d
        (insert left right label arity name site (.value (.var j)) body) =
      walk r (fuel + 1) {g with recursive := none} (some d)
        (insert left right label arity name site (.value (.var j)) body) := by
    simp [enter, key, insert, subject]
  intro old jobs ok
  rw [shape] at ok
  obtain ⟨a,b,c,prior,split,edit⟩ :=
    branch left right label arity name r fuel {g with recursive := none} (some d)
      site (.value (.var j)) old jobs ok
  refine ⟨a,b,c,prior,split,?_⟩
  intro new replacement read
  rw [shape]
  exact edit new replacement read

/-- A successful invocation supplies exactly the verifier's continuation
context. The obligations for the premises survive any subsequent edit. -/
theorem afterCall (call : Invocation) (hint : Hint) (scope : CallScope)
    (ready : callScope r g site name call hint = .ok scope) :
    Frame (walk r (fuel + 1) g kind) (Code.invoke site name call hint)
      (walk r fuel scope.child none) := by
  intro old jobs ok
  rw [walk] at ok
  dsimp only at ok
  rw [ready] at ok
  cases h : walk r fuel scope.child none old with
  | error e => simp [bind, Except.bind, h] at ok
  | ok xs =>
    simp [bind, Except.bind, pure, Except.pure, h] at ok
    refine ⟨scope.required, xs, [], rfl, by simp [ok], ?_⟩
    intro new replacement checked
    rw [walk]
    simp [ready, bind, Except.bind, pure, Except.pure, checked]

end Frame
end Alaya.Language.Intent
