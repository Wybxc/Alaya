/-! Layouts and addresses for a 64-bit target. The address and its
provenance are separate. Reusing storage never revives an old pointer.
See RefinedRust's Radium layout.v, int_type.v and loc.v. -/
namespace Svr.Semantics.Radium

structure Layout where
  size : Nat
  alignLog : Nat
  deriving DecidableEq, Repr

def Layout.align (l : Layout) : Nat := 2 ^ l.alignLog

def Layout.wellFormed (l : Layout) : Bool := l.size % l.align == 0

def Layout.array (l : Layout) (n : Nat) : Layout := {l with size := l.size * n}

inductive Width where
  | w8 | w16 | w32 | w64 | w128
  deriving DecidableEq, Repr

def Width.log : Width → Nat
  | .w8 => 0 | .w16 => 1 | .w32 => 2 | .w64 => 3 | .w128 => 4

def Width.bytes (w : Width) := 2 ^ w.log
def Width.layout (w : Width) : Layout := ⟨w.bytes, w.log⟩

structure IntType where
  width : Width
  signed : Bool
  deriving DecidableEq, Repr

def IntType.layout (ty : IntType) := ty.width.layout
def IntType.modulus (ty : IntType) : Int := 256 ^ ty.width.bytes
def IntType.min (ty : IntType) : Int := if ty.signed then -(ty.modulus / 2) else 0
def IntType.max (ty : IntType) : Int := if ty.signed then ty.modulus / 2 - 1 else ty.modulus - 1
def IntType.contains (ty : IntType) (z : Int) : Bool := ty.min ≤ z && z ≤ ty.max

def IntType.usize : IntType := ⟨.w64, false⟩
def IntType.isize : IntType := ⟨.w64, true⟩

theorem IntType.modulus_pos (ty : IntType) : 0 < ty.modulus := by
  unfold modulus
  exact Int.pow_pos (by decide)

theorem IntType.even_modulus (ty : IntType) : ty.modulus / 2 * 2 = ty.modulus := by
  rcases ty with ⟨w,_⟩
  cases w <;> unfold modulus <;> dsimp only <;> decide

inductive Provenance where
  | none
  | alloc (id : Nat)
  | function
  deriving DecidableEq, Repr

structure Loc where
  provenance : Provenance
  addr : Int
  deriving DecidableEq, Repr

def Loc.null : Loc := ⟨.none, 0⟩
def Loc.fn (addr : Int) : Loc := ⟨.function, addr⟩
def Loc.aligned (p : Loc) (l : Layout) : Bool := p.addr % l.align == 0
def Loc.shift (p : Loc) (bytes : Int) : Loc := {p with addr := p.addr + bytes}
def Loc.offset (p : Loc) (l : Layout) (n : Int) : Loc := p.shift (n * l.size)
def Loc.wrappingOffset (p : Loc) (l : Layout) (n : Int) : Loc :=
  {p with addr := (p.offset l n).addr % IntType.usize.modulus}

@[simp] theorem Loc.shift_provenance (p : Loc) (d : Int) :
    (p.shift d).provenance = p.provenance := rfl

@[simp] theorem Loc.shift_shift (p : Loc) (a b : Int) :
    (p.shift a).shift b = p.shift (a + b) := by simp [shift, Int.add_assoc]

end Svr.Semantics.Radium
