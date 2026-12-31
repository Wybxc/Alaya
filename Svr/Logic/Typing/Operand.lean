import Svr.Logic.Types.Basic

/-! Typed operands are justified by initialization. A typed rvalue
additionally records a target word format, arity, and the proof that
mathematical evaluation agrees with machine arithmetic. -/
namespace Svr.Logic
open Svr.Semantics Svr.Rust Memory

def reads : Scalar → List Nat
  | .num _ => []
  | .slot i => [i]
  | .bin _ a b => reads a ++ reads b

def exactFields : Rvalue → List Scalar
  | .fields xs => xs
  | .arithmetic op a b flag =>
    .bin op.op a b :: (if flag then [.num 0] else [])

/-- The full read set of a decoded operand must be initialized. -/
abbrev TypedOperand (init : List Nat) (e : Scalar) := reads e ⊆ init

structure TypedRvalue (init : List Nat) (s : Values) (rhs : Rvalue) (ts : List ScalarType) : Prop where
  used : (exactFields rhs).flatMap reads ⊆ init
  native : Representable ts
  width : ts.length = (exactFields rhs).length
  valid : fits (values s (exactFields rhs)) 0 ts

variable {h : Radium.Heap} {xs : Fields} {init : List Nat} {s : Values}

def TypedRvalue.value {rhs ts} (p : TypedRvalue init s rhs ts) : TypedValue ts where
  data := (values s (exactFields rhs)).data
  width := by simp [values,ofFields,p.width]
  valid := p.valid

namespace Memory

theorem Knows.eval (k : Knows h xs init s) {e : Scalar} (used : TypedOperand init e) :
    evaluate h xs e = some (e.eval s) := by
  induction e with
  | num => rfl
  | slot i => exact k i (used (by simp [reads]))
  | bin op a b la lb =>
    have left := la (fun _ h => used (by simp [reads,h]))
    have right := lb (fun _ h => used (by simp [reads,h]))
    simp [evaluate,left,right,Scalar.eval]

theorem Knows.operands (k : Knows h xs init s) {es : List Scalar} (used : es.flatMap reads ⊆ init) :
    Semantics.operands h xs es = some (values s es) := by
  have all : es.mapM (evaluate h xs) = some (es.map (Scalar.eval s)) := by
    refine traverse.mpr ⟨by simp, ?_⟩
    intro j e hx
    have sub : reads e ⊆ init := fun _ h => used
      (List.mem_flatMap.mpr ⟨e,List.mem_of_getElem? hx,h⟩)
    simp [k.eval sub,hx]
  simp [Semantics.operands,values,all]

theorem assign_exact {rhs : Rvalue} {ts : List ScalarType}
    (k : Knows h xs init s) (typed : TypedRvalue init s rhs ts) :
    rhs.eval h xs ts = some (values s (exactFields rhs)) := by
  obtain ⟨used,native,width,ok⟩ := typed
  cases rhs with
  | fields es => exact k.operands used
  | arithmetic op a b flag =>
    cases ts with
    | nil => simp [exactFields] at width
    | cons ty ts =>
      have valid : ty.word.contains (op.op.apply (a.eval s) (b.eval s)) = true := by
        apply (native ty (by simp)).encoded
        simpa [values, exactFields, Scalar.eval, ofFields, Values.get] using And.intro ok.1 ok.2.1
      have la : reads a ⊆ init := fun _ h => used (by simp [exactFields,reads,h])
      have lb : reads b ⊆ init := fun _ h => used (by simp [exactFields,reads,h])
      cases flag <;>
        simp [Rvalue.eval, k.eval la, k.eval lb, exactFields,values, Scalar.eval,
          Radium.IntType.overflowing_of_fits valid]

end Memory
end Svr.Logic
