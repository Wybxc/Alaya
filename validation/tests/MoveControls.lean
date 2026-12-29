import Validation.Transform.Execute

namespace MoveControls
open Svr.Owned Validation.Math.Expressions

example (a b : Expr) : exec (fun e => .ok e) (boxes a b)
    (.node .add (.move (.unbox .lhs)) (.move (.unbox .lhs))) = .error .invalidMove := rfl

open Svr.Substitution

/-- A malformed extractor cannot silently duplicate a moved child. -/
example (a b : Expr) :
    execute {code with add := {code.add with right := .unbox .lhs}} 0 b 2
      (.add (.const 1) a) = .error .invalidMove := rfl

end MoveControls
