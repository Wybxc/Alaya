import Svr.Rust.Types
import Svr.Rust.Scalar
import Svr.Semantics.Radium.Handle

/-! A finite sequence of observations for contracts and the external ABI.
An address observation carries provenance, but grants no access to a heap. -/
namespace Svr.Semantics
open Svr.Rust

structure Values where
  data : List Int
  deriving DecidableEq, Repr, Lean.ToExpr

def Values.get (v : Values) (i : Nat) : Int := v.data[i]?.getD 0
instance : CoeFun Values (fun _ => Nat → Int) := ⟨Values.get⟩

def ofFields (xs : List Int) : Values := ⟨xs⟩

def snapshot (s : Values) (base count : Nat) : List Int :=
  (List.range' base count).map s.get

theorem snapshot_fields (xs : List Int) : snapshot (ofFields xs) 0 xs.length = xs := by
  apply List.ext_getElem
  · simp [snapshot]
  · intro i _ bound
    simp [snapshot, ofFields, Values.get, bound]

def bit (p : Prop) [Decidable p] : Int := if p then 1 else 0

def _root_.Svr.Rust.Op.apply (a b : Int) : Op → Int
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .eq => bit (a = b)
  | .ne => bit (a ≠ b)
  | .lt => bit (a < b)
  | .le => bit (a ≤ b)
  | .and => bit (a = 1 ∧ b = 1)
  | .or => bit (a = 1 ∨ b = 1)
  | .sameAddress => bit (a % Radium.Handle.radix = b % Radium.Handle.radix)

def _root_.Svr.Rust.Scalar.eval (s : Values) : Scalar → Int
  | .num v => v
  | .slot i => s i
  | .bin op a b => op.apply (a.eval s) (b.eval s)

def values (s : Values) (es : List Scalar) : Values :=
  ofFields (es.map (Scalar.eval s))

end Svr.Semantics

namespace Svr.Rust
open Svr.Semantics.Radium

def Layout.physical (l : Svr.Rust.Layout) : Svr.Semantics.Radium.Layout := ⟨l.size,l.align.log2⟩

namespace ScalarType

/-- The size is supplied by rustc. A single-variant ZST has an implicit
zero discriminant, represented by one byte only in the external value ABI. -/
def word (t : ScalarType) : IntType :=
  if t.isAddress then ⟨.w128,false⟩ else
  let width := match t.layout.size with
    | 2 => Width.w16
    | 4 => .w32
    | 8 => .w64
    | 16 => .w128
    | _ => .w8
  ⟨width,t.signed⟩

def lo (t : ScalarType) : Int :=
  match t.validity with
  | .address false => 1
  | .integer => t.word.min
  | _ => 0

def hi (t : ScalarType) : Int :=
  match t.validity with
  | .address _ | .rawAddress | .integer => t.word.max
  | .boolean => 1
  | .tag n => (n : Int) - 1

def Representable (t : ScalarType) : Prop :=
  t.word.min ≤ t.lo ∧ t.lo ≤ t.hi ∧ t.hi ≤ t.word.max ∧
    (if t.isAddress then t.layout = ⟨8,8⟩ ∧ t.signed = false
     else t.layout.size = t.word.width.bytes ∨ (t.layout.size = 0 ∧ t.validity = .tag 1))

instance (t : ScalarType) : Decidable t.Representable := by
  unfold Representable
  infer_instance

theorem Representable.encoded {t : ScalarType} {z : Int} (h : t.Representable)
    (fits : t.lo ≤ z ∧ z ≤ t.hi) : t.word.contains z = true := by
  simp only [IntType.contains, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨Int.le_trans h.1 fits.1, Int.le_trans fits.2 h.2.2.1⟩

end ScalarType
end Svr.Rust

namespace Svr.Semantics
open Svr.Rust

abbrev Representable (types : List ScalarType) := ∀ t ∈ types, t.Representable

def fits (s : Values) (base : Nat) : List ScalarType → Prop
  | [] => True
  | t :: ts => t.lo ≤ s base ∧ s base ≤ t.hi ∧ fits s (base + 1) ts

instance fitsDec (s : Values) (i : Nat) (rs : List ScalarType) : Decidable (fits s i rs) :=
  match rs with
  | [] => isTrue trivial
  | t :: ts =>
    have := fitsDec s (i + 1) ts
    show Decidable (t.lo ≤ s i ∧ s i ≤ t.hi ∧ fits s (i + 1) ts) from inferInstance

end Svr.Semantics
