import Alaya.Program.Basic
import Alaya.Language.Audit
import Alaya.Language.Export
import Alaya.Examples.Expressions

namespace Alaya.Language
open Alaya Alaya.Proof

/-- Constructor fields occur in source order. Each recursive position
must be justified by a premise of the registered eliminator. -/
structure Constructor where
  label : String
  id : String
  fields : Nat
  recursive : List Nat := []
  deriving Repr

structure Family where
  id : String
  principle : String
  cases : List Constructor
  deriving Repr

structure Cover where
  id : String
  premises : Nat
  cases : List (String × Nat)
  deriving Repr

/-- An ordered pair of relation heads has one distinguished composition
theorem. Its type arguments are the common arguments of the relations. -/
structure CompositionRule where
  left : String
  right : String
  result : String
  rule : String
  deriving Repr, Lean.ToExpr, DecidableEq

namespace CompositionRule

def select (rules : List CompositionRule) (a b : String) : Option CompositionRule :=
  match rules.filter (fun j => j.left == a && j.right == b) with
  | [j] => some j
  | _ => none

theorem select_iff (rules : List CompositionRule) (a b : String) (j : CompositionRule) :
    select rules a b = some j ↔
      rules.filter (fun k => k.left == a && k.right == b) = [j] := by
  unfold select
  cases rules.filter (fun k => k.left == a && k.right == b) with
  | nil => simp
  | cons k tail => cases tail <;> simp

end CompositionRule

structure Basis where
  env : Proof.Environment
  families : List Family
  defaults : List String
  covers : List Cover := []
  /-- Relations can share the same reasoning syntax. -/
  composition : List (String × String) := []
  mixed : List CompositionRule := []

/-- Preserve the homogeneous registration API. The planner sees a
single table and rejects ambiguity before considering permissions. -/
def Basis.joins (b : Basis) : List CompositionRule :=
  (b.composition.map fun (r, id) => ⟨r, r, r, id⟩) ++ b.mixed

/-- Narrow the independent registry in one place, including the rules
used by induction, default search and calculation composition. -/
def Basis.filterRules (b : Basis) (keep : String → Bool) : Basis :=
  { b with
    env := { b.env with rules := b.env.rules.filter (keep ·.id) }
    defaults := b.defaults.filter keep
    families := b.families.filter (keep ·.principle)
    covers := b.covers.filter (keep ·.id)
    composition := b.composition.filter (keep ·.2)
    mixed := b.mixed.filter (keep ·.rule) }

theorem Basis.filtered_rules (b : Basis) (keep : String → Bool) (r : Rule) :
    r ∈ (b.filterRules keep).env.rules ↔ r ∈ b.env.rules ∧ keep r.id = true :=
  List.mem_filter

theorem Basis.filtered_defaults (b : Basis) (keep : String → Bool) (id : String) :
    id ∈ (b.filterRules keep).defaults ↔ id ∈ b.defaults ∧ keep id = true :=
  List.mem_filter

/-- A verifier may remove a registered helper when proving a theorem
with that exact statement. The certificate cannot request this change. -/
def Basis.without (b : Basis) (id : String) : Basis := b.filterRules (· != id)

theorem Basis.without_rules (b : Basis) (id : String) (r : Rule) :
    r ∈ (b.without id).env.rules ↔ r ∈ b.env.rules ∧ r.id ≠ id := by
  simp [Basis.without, Basis.filtered_rules]

namespace Standard
open Alaya.Examples.Expressions

def extra : List (Entry model) := [
  ⟨⟨"False", "False", "False", 0, .prop⟩, fun _ => False⟩,
  ⟨⟨"Or", "Or", "Or", 0, .prop ⇒ᵀ .prop ⇒ᵀ .prop⟩, fun _ => Or⟩
]

def library : Library model := ⟨extra ++ lib.entries⟩

theorem conditional (P G : Prop) (yes : P → G) (no : (P → False) → G) : G :=
  Alaya.Program.Block.establishes
    (Alaya.Program.branch P (Classical.em P) (.ret ()) (.ret ())) ⟨yes, no⟩

theorem disjunction (P Q G : Prop) (h : Or P Q) (left : P → G) (right : Q → G) : G :=
  h.elim left right

theorem leTrans (a b c : Nat) : Nat.le a b → Nat.le b c → Nat.le a c := Nat.le_trans
theorem eqTrans (A : Type) (a b c : A) : a = b → b = c → a = c := Eq.trans

theorem nextBound (a b : Int) : Int.lt a b → Int.le (Int.add a (Int.ofNat 1)) b :=
  fun h => Int.add_one_le_of_lt h
theorem strictEnd (a b c : Int) : Int.le a b → Int.lt b c → Int.lt a c :=
  fun h k => Int.lt_of_le_of_lt h k

theorem orLeft (P Q : Prop) : P → Or P Q := Or.inl
theorem orRight (P Q : Prop) : Q → Or P Q := Or.inr

def coreRules : List Rule := [
  rule%[library] "proof.cut" Alaya.Program.cut,
  rule%[library] "proof.obtain" Alaya.Program.any_witness,
  rule%[library] "proof.if" conditional,
  rule%[library] "proof.or" disjunction,
  rule%[library] "Int.next_le_of_lt" nextBound,
  rule%[library] "Int.lt_of_le_of_lt" strictEnd,
  rule%[library] "Or.left" orLeft,
  rule%[library] "Or.right" orRight,
  rule%[library] "Eq.trans" eqTrans,
  rule%[library] "Nat.le_trans" leTrans
]

/-- The append theorem is a goal in this project. Remove it before
publishing the search catalog or checking author-written proof programs.
Input.check independently rejects any rule with the same statement. -/
def available : List Rule :=
  (coreRules ++ environment.rules).filter (·.id != "List.append_assoc")

def profile : Basis where
  env := ⟨types, model, library, ``library, available⟩
  families := [
    ⟨"List", "List.induction", [⟨"Nil", "List.nil", 0, []⟩, ⟨"Cons", "List.cons", 2, [1]⟩]⟩,
    ⟨"Bool", "Bool.induction", [⟨"true", "Bool.true", 0, []⟩, ⟨"false", "Bool.false", 0, []⟩]⟩,
    ⟨"Expr", "Expr.induction", [
      ⟨"Const", "Expr.const", 1, []⟩, ⟨"Var", "Expr.var", 1, []⟩,
      ⟨"Add", "Expr.add", 2, [0,1]⟩, ⟨"Mul", "Expr.mul", 2, [0,1]⟩]⟩]
  defaults := ["True.intro", "List.nil_append", "List.cons_append", "List.append_nil",
    "List.reverse_nil", "List.reverse_cons", "List.length_nil", "List.length_cons",
    "List.filter_nil", "List.filter_cons", "Bool.cases_true", "Bool.cases_false",
    "Nat.le_refl", "Nat.succ_le_succ", "Nat.le_step", "Int.le_refl",
    "Expr.subst_const", "Expr.subst_var", "Expr.subst_add", "Expr.subst_mul",
    "Expr.eval_const", "Expr.eval_var", "Expr.eval_add", "Expr.eval_mul",
    "Expr.simplify_const", "Expr.simplify_var", "Expr.simplify_add", "Expr.simplify_mul"]
  covers := [⟨"proof.if", 0, [("case0", 0), ("case1", 0)]⟩,
    ⟨"proof.or", 1, [("Left", 0), ("Right", 0)]⟩,
    ⟨"Int.le_cases", 0, [("Ordered", 0), ("Reversed", 0)]⟩]
  composition := [("Eq", "Eq.trans"), ("Nat.le", "Nat.le_trans"), ("Int.le", "Int.le_trans")]

  mixed := [⟨"Int.le", "Int.lt", "Int.lt", "Int.lt_of_le_of_lt"⟩]

run_meta Alaya.Language.audit [``conditional, ``disjunction, ``leTrans, ``eqTrans, ``strictEnd,
  ``CompositionRule.select_iff]

end Standard
end Alaya.Language
