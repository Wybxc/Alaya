import Svr.Program.Point
import Svr.Program.Scalar
import Svr.Logic.WP
import Alaya.Language.Audit

/-! A finite, first-order MIR fragment. Scalar slots denote mathematical
integers. The frontend flattens products and gives each slot a machine
range. Each write must fit, including intermediate arithmetic whose
result is subsequently discarded. -/
namespace Svr.Program
open Svr.Logic
open Svr.Spec Svr.Rust
open Lean

/-- Arithmetic conditions and interpreted ghost predicates are both
propositions about the current store. Executable code cannot inspect them. -/
structure Signature where
  inputs : List Range
  outputs : List Range
  requires : Store → Prop
  ensures : Store → Prop

/-- The postcondition always sees the original argument values. -/
def Signature.contract (sig : Signature) : Contract Store Store where
  pre s := fits s 0 sig.inputs ∧ sig.requires s
  post s result := fits result 0 sig.outputs ∧ sig.ensures
    (fun i => if i < sig.inputs.length then s i else result (i - sig.inputs.length))

structure Provider where
  signature : Signature
  valid : signature.contract.Valid

/-- Read all operands from the old state before writing any destinations. -/
def values (s : Store) (es : List Scalar) : Store :=
  fun i => ((es.map (Scalar.eval s))[i]?).getD 0

def update (s : Store) (base width : Nat) (v : Store) : Store :=
  fun i => if base ≤ i ∧ i < base + width then v (i - base) else s i

inductive Code where
  | ret (base : Nat)
  | fail
  | assign (base : Nat) (types : List Range) (xs : List Scalar) (next : Code)
  | proof (point : Point) (how : Method) (cut : Option Scalar) (next : Code)
  | guard (p : Scalar) (next : Code)
  | branch (p : Scalar) (yes no : Code)
  | call (target : Nat) (args : List Scalar) (base width : Nat) (next : Code)
  deriving ToExpr

/-- Failing edges have no admissible normal exit. A call consumes just
the checked contract. Its continuation handles every permitted result. -/
def Code.denote (lib : List Provider) (s : Store) : Code → Block Store
  | .ret base => Svr.Logic.ret (fun i => s (base + i))
  | .fail => .skip
  | .assign base types xs next =>
    let t := update s base xs.length (values s xs)
    establish (types.length = xs.length ∧ fits t base types) (next.denote lib t)
  | .proof point how cut next => checkpoint point how s cut (next.denote lib s)
  | .guard p next => establish (p.eval s = 1) (next.denote lib s)
  | .branch p yes no =>
    Svr.Logic.branch (p.eval s = 1) (Classical.em _) (yes.denote lib s) (no.denote lib s)
  | .call target args base width next =>
    match lib[target]? with
    | none => .skip
    | some f =>
      establish (args.length = f.signature.inputs.length ∧ width = f.signature.outputs.length) <|
        invoke f.signature.contract f.valid (values s args) fun out =>
          next.denote lib (update s base width out)

structure Function where
  signature : Signature
  body : Code

def Function.Correct (f : Function) (lib : List Provider) : Prop :=
  Checks f.signature.contract (fun s => f.body.denote lib s)

theorem Function.valid (f : Function) (lib : List Provider) (h : f.Correct lib) :
    f.signature.contract.Valid :=
  Svr.Logic.valid (body := fun s => f.body.denote lib s) h

theorem Function.safe (f : Function) (lib : List Provider) (h : f.Correct lib) (s : Store)
    (pre : f.signature.contract.pre s) :
    Block.Safe (f.body.denote lib s) False (f.signature.contract.post s) :=
  (weakest _ _ _).mpr (h s) pre

theorem wp_fail (K : Store → Prop) : wp .skip K ↔ False := Iff.rfl

run_meta Alaya.Language.audit [``Function.safe, ``Function.valid]

end Svr.Program
