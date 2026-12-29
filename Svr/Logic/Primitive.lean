import Svr.Semantics.Rvalue

/-! Symbolic rules for scalar right-hand sides. The proof must show that
the mathematical result fits before the continuation gets a zero overflow
bit. This obligation remains present when rustc omits its debug assert. -/
namespace Svr.Logic
open Svr.Semantics Svr.Rust

def exactFields : Rvalue → List Scalar
  | .fields xs => xs
  | .arithmetic op a b flag =>
    .bin op.op a b :: (if flag then [.num 0] else [])

theorem assign_exact {s : Store} {rhs : Rvalue} {types : List Range} {base : Nat}
    (native : Representable types) (width : types.length = (exactFields rhs).length)
    (ok : fits (update s base (exactFields rhs).length (values s (exactFields rhs))) base types) :
    rhs.store s types = some (values s (exactFields rhs)) := by
  have exactWrite := materialize_assign native width ok
  cases rhs with
  | fields xs => exact exactWrite
  | arithmetic op a b flag =>
    cases types with
    | nil => simp [exactFields] at width
    | cons ty ts =>
      have valid : ty.word.contains (op.op.apply (a.eval s) (b.eval s)) = true := by
        apply (native ty (by simp)).encoded
        have first := And.intro ok.1 ok.2.1
        simpa [update, values, exactFields, Scalar.eval] using first
      cases flag <;>
        simpa [Rvalue.store, exactFields, materialize, Scalar.eval,
          Radium.IntType.overflowing_of_fits valid] using exactWrite

end Svr.Logic
