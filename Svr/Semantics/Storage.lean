import Svr.Rust.CFG

/-! StorageLive and StorageDead govern physical storage independently of the
borrow checker. A fresh stack slot starts uninitialized. A retired slot
cannot be read or written, even if the old store still contains its bits.
Locals without markers are live for the entire activation. -/
namespace Svr.Semantics
open Svr.Rust

structure Storage where
  vacant : List Local
  initialized : List Nat
  deriving DecidableEq, Lean.ToExpr, Repr

def _root_.Svr.Rust.Local.overlaps (place : Local) (base width : Nat) : Bool :=
  match place with
  | .slots start size => width != 0 && size != 0 && start < base + width && base < start + size
  | .pointer _ => false

def validateStorage (cfg : CFG) : Except String Unit := do
  let managed := cfg.managed
  for place in managed do
    match place with
    | .pointer h =>
      if h == 0 || cfg.layout.roots.any (·.holder == h) then
        throw "invalid storage marker for an argument or return pointer"
    | .slots base width =>
      let start := cfg.layout.inputs.length + cfg.layout.outputs.length
      unless start ≤ base && 0 < width && base + width ≤ start + cfg.locals.length do
        throw "storage marker outside the local frame"
      if managed.any fun p => p != place && p.overlaps base width then
        throw "overlapping local storage markers"

def Storage.entry (cfg : CFG) : Storage :=
  ⟨cfg.managed, List.range cfg.layout.inputs.length⟩

def Storage.change (m : Storage) (place : Local) (live : Bool) : Storage :=
  let vacant := if live then m.vacant.erase place
    else if m.vacant.contains place then m.vacant else place :: m.vacant
  let ready := match place with
    | .slots base width => m.initialized.filter fun i => i < base || base + width ≤ i
    | .pointer _ => m.initialized
  ⟨vacant, ready⟩

def Storage.register (m : Storage) (h : Nat) : Except String Unit := do
  if m.vacant.contains (.pointer h) then throw s!"unallocated pointer _{h}"

def Storage.check (m : Storage) (base width : Nat) (read : Bool) : Except String Unit := do
  if m.vacant.any (·.overlaps base width) then throw s!"unallocated storage at slot {base}"
  if read then
    if let some i := (List.range width).find? (fun i => !m.initialized.contains (base+i)) then
      throw s!"uninitialized slot {base+i}"

/-- A canonical order keeps a join independent of the order of unrelated writes. -/
def Storage.written (m : Storage) (size base width : Nat) : Storage :=
  {m with initialized := (List.range size).filter fun i =>
    (base ≤ i && i < base + width) || m.initialized.contains i}

theorem Storage.fresh {m : Storage} {base width i : Nat} (bound : i < width) (live : Bool) :
    base+i ∉ (m.change (.slots base width) live).initialized := by
  simp [change]
  omega

theorem Storage.dead {m : Storage} {base width : Nat} (pos : 0 < width) (read : Bool) :
    (m.change (.slots base width) false).check base width read =
      .error s!"unallocated storage at slot {base}" := by
  have present : Local.slots base width ∈ (m.change (.slots base width) false).vacant := by
    simp [change]
    split <;> simp_all
  have blocked : (m.change (.slots base width) false).vacant.any (·.overlaps base width) := by
    exact List.any_eq_true.mpr ⟨_, present, by simp [Local.overlaps, pos, Nat.ne_of_gt pos]⟩
  simp [check, blocked]
  rfl

end Svr.Semantics
