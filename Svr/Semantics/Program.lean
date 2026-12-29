import Svr.Semantics.Storage

/-! A program is a shared table of definitions. Calling slot i looks up
the corresponding Rust identity in this table. The identity can name any
definition, including the current function or a mutually recursive peer.
No proof order, call depth or stack bound enters this lookup. -/
namespace Svr.Semantics
open Svr.Rust Lean

structure Body where
  cfg : CFG
  imports : List Svr.Rust.Signature
  deriving ToExpr

def Body.fields (b : Body) := b.cfg.fieldTypes
def Body.height (b : Body) := b.cfg.blocks.foldl (fun n block => n + block.statements.length + 1) 0

abbrev FunctionId := String

structure FunctionDef where
  id : FunctionId
  body : Body
  imports : List FunctionId
  deriving ToExpr

structure Program where
  definitions : List FunctionDef
  deriving ToExpr

def Program.lookup (p : Program) (id : FunctionId) : Option FunctionDef :=
  p.definitions.find? (·.id == id)

structure Image where
  program : Program
  entry : FunctionDef

def Image.body (i : Image) := i.entry.body
def Image.id (i : Image) := i.entry.id

def Program.image (p : Program) (id : FunctionId) : Option Image :=
  (p.lookup id).map (Image.mk p)

/-- Focus a program on its entry point, also making that definition
available to all other functions in the table. -/
def Image.root (entry : FunctionDef) (others : List FunctionDef := []) : Image :=
  ⟨⟨entry :: others⟩,entry⟩

def Image.target (i : Image) (slot : Nat) : Option Image :=
  i.entry.imports[slot]?.bind i.program.image

theorem Image.target_program {i j : Image} {slot : Nat} (eq : i.target slot = some j) :
    j.program = i.program ∧ i.entry.imports[slot]? = some j.id := by
  obtain ⟨id,atSlot,found⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨body,get,rfl⟩ := Option.map_eq_some_iff.mp found
  have e := List.find?_some get
  exact ⟨rfl,by rw [atSlot]; exact congrArg some (beq_iff_eq.mp e).symm⟩

end Svr.Semantics
