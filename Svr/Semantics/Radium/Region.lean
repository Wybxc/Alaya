import Svr.Semantics.Radium.Heap

/-! Byte regions are addresses paired with the layout of one access. Two
fields may share provenance and have different sizes and alignments. -/
namespace Svr.Semantics.Radium

structure Region where
  loc : Loc
  layout : Layout
  deriving DecidableEq, Repr

namespace Region

def Apart (a b : Region) : Prop :=
  a.loc.provenance ≠ b.loc.provenance ∨
    a.loc.addr + (a.layout.size : Int) ≤ b.loc.addr ∨
    b.loc.addr + (b.layout.size : Int) ≤ a.loc.addr

theorem Apart.symm {a b : Region} (h : Apart a b) : Apart b a :=
  h.elim (fun ne => .inl ne.symm) (fun sep => .inr sep.symm)

def read (a : Region) (h : Heap) : Option Value :=
  (h.read a.loc a.layout .sc).map Prod.fst

def write (a : Region) (h : Heap) (v : Value) : Option Heap :=
  h.write a.loc a.layout .sc v

end Region
end Svr.Semantics.Radium
