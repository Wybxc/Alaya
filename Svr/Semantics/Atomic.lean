import Svr.Semantics.Frame
import Svr.Semantics.Radium.Arithmetic

/-! Sequentially consistent operations on integer fields. The two memory
accesses of a read-modify-write are a single reduction. No intermediate
heap can be observed by a concurrent step. -/
namespace Svr.Semantics
open Svr.Rust

inductive Rmw where
  | swap | add | sub
  deriving DecidableEq, Repr, Lean.ToExpr

namespace Rmw

def Supported (t : ScalarType) : Prop :=
  t.validity = .integer ∧ t.layout.size ∈ [1,2,4,8] ∧ t.layout.align = t.layout.size

instance (t : ScalarType) : Decidable (Supported t) := by
  unfold Supported
  infer_instance

def next (op : Rmw) (t : ScalarType) (old arg : Int) : Int :=
  match op with
  | .swap => arg
  | .add => t.word.wrap (old + arg)
  | .sub => t.word.wrap (old - arg)

theorem fits (op : Rmw) {t : ScalarType} (ok : Supported t) (old : Int) {arg : Int}
    (valid : t.lo ≤ arg ∧ arg ≤ t.hi) :
    t.lo ≤ op.next t old arg ∧ op.next t old arg ≤ t.hi := by
  have wraps (z : Int) : t.lo ≤ t.word.wrap z ∧ t.word.wrap z ≤ t.hi := by
    simpa [ScalarType.lo, ScalarType.hi, ok.1, Radium.IntType.contains] using
      t.word.wrap_contains z
  cases op
  · exact valid
  · exact wraps _
  · exact wraps _

def run (op : Rmw) (x : Field) (arg : Int) (h : Radium.Heap) : Option (Int × Radium.Heap) := do
  guard (Supported x.type ∧ x.type.lo ≤ arg ∧ arg ≤ x.type.hi)
  let old ← x.load h
  let t ← x.store h (op.next x.type old arg)
  return (old,t)

theorem run_of {op : Rmw} {x : Field} {h t : Radium.Heap} {old arg : Int}
    (ok : Supported x.type) (valid : x.type.lo ≤ arg ∧ arg ≤ x.type.hi)
    (read : x.load h = some old) (write : x.store h (op.next x.type old arg) = some t) :
    op.run x arg h = some (old,t) := by
  simp [run,guard,ok,valid,read,write]

end Rmw
end Svr.Semantics
