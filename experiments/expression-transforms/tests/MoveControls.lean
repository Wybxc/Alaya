import Transforms.Substitution.Refinement

namespace MoveControls
open Transforms.Runtime Laws.Math.Expressions

example (a b : Expr) : exec (fun e => .ok e) (boxes a b)
    (.node .add (.move (.unbox .lhs)) (.move (.unbox .lhs))) = .error .invalidMove := rfl

open Transforms.Substitution

/-- A malformed extractor cannot silently duplicate a moved child. -/
example (a b : Expr) :
    execute {code with add := {code.add with right := .unbox .lhs}} 0 b 2
      (.add (.const 1) a) = .error .invalidMove := rfl

end MoveControls

namespace MoveControls.Runtime
open Transforms.Runtime

def dropLeft : Program :=
  { simplify with
    add := .bind .lhs (.call (.unbox .lhs))
      (.matchZero (.call (.unbox .rhs)) (.ret .zero) .rhs
        (.node .add (.move (.local .lhs)) (.move (.local .rhs)))) }

theorem bad_source : render dropLeft ≠ source := by decide +kernel

open Laws.Math.Expressions in
theorem counterexample :
    Runs dropLeft (.add (.var 0) (.const 0)) (.const 0) ∧
    (Expr.add (.var 0) (.const 0)).eval (fun _ => 1) ≠ (Expr.const 0).eval (fun _ => 1) :=
  ⟨⟨2, rfl⟩, by decide⟩

run_meta Alaya.Language.audit [``bad_source, ``counterexample]

end MoveControls.Runtime

namespace MoveControls.Substitution
open Laws.Math.Expressions Transforms.Substitution

theorem swapped : render {code with test := .ne} ≠ source := by decide +kernel

theorem wrong_guard :
    Runs {code with test := .ne} ⟨.var 0, 0, .const 7⟩ (.var 0) ∧
    (Expr.var 0).eval (fun _ => 0) ≠ (Expr.const 7).eval (fun _ => 0) :=
  ⟨⟨1, rfl⟩, by decide⟩

run_meta Alaya.Language.audit [``swapped, ``wrong_guard]

end MoveControls.Substitution
