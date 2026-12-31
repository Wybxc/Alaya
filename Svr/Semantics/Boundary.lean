import Svr.Semantics.Run

/-! The program language starts functions in an existing physical heap.
Each internal transition uses the same small step as the executable CFG.
A client can continue to use the supplied addresses after return. -/
namespace Svr.Semantics.Boundary
open Svr.Rust (Rmw)

abbrev Values := Svr.Semantics.Values
abbrev Output := Svr.Semantics.Output

structure Arguments where
  input : Values
  lent : Fields

inductive Expr where
  | call (image : Image) (args : Arguments)
  | active (c : Config)
  | read (x : Field)
  | write (x : Field) (z : Int)
  | rmw (op : Rmw) (x : Field) (arg : Int)
  | fork (child : Expr)
  | observe (xs : Fields)
  | allocate (layout : Radium.Layout) (contents : Radium.Value)
  | release (ptr : Radium.Loc) (layout : Radium.Layout)
  | seq (e : Expr) (next : Output → Expr)
  | value (r : Output)

def toVal : Expr → Option Output
  | .value r => some r
  | _ => none

inductive Physical : Expr → Radium.Heap → Expr → Radium.Heap → List Expr → Prop where
  | call {image args h m} :
      start image h args.lent args.input = some (m : Machine) →
      Physical (.call image args) h (.active m.config) m.heap []
  | compute {c h es d} :
      Step ⟨c,h⟩ es d → Physical (.active c) h (.active d.config) d.heap []
  | finish {r h} : Physical (.active (.returning r [])) h (.value r) h []
  | read {x : Field} {h z} :
      x.load h = some z → Physical (.read x) h (.value ⟨ofFields [z],none⟩) h []
  | write {x : Field} {h z t} :
      x.store h z = some t → Physical (.write x z) h (.value ⟨ofFields [z],none⟩) t []
  | rmw {op : Rmw} {x arg h old t} :
      op.run x arg h = some (old,t) →
      Physical (.rmw op x arg) h (.value ⟨ofFields [old],none⟩) t []
  | fork {child h} : Physical (.fork child) h (.value ⟨ofFields [],none⟩) h [child]
  | observe {xs h vs} : loadFields h xs = some vs →
      Physical (.observe xs) h (.value ⟨ofFields vs,none⟩) h []
  | allocate {h : Radium.Heap} {l v p t} : h.allocate .heap l v = some (p,t) →
      Physical (.allocate l v) h
        (.value ⟨ofFields [Radium.Handle.observe p],some (Radium.pointerBytes p)⟩) t []
  | release {h : Radium.Heap} {p l t} : h.free .heap p l = some t →
      Physical (.release p l) h (.value ⟨ofFields [],none⟩) t []
  | move {e h d t fs k} : Physical e h d t fs → Physical (.seq e k) h (.seq d k) t fs
  | resume {r h k} : Physical (.seq (.value r) k) h (k r) h []

/-- The scheduler chooses a thread. Once it is selected, the next
physical configuration and the list of spawned children are fixed. -/
theorem Physical.unique {e h a t fs b u gs} (p : Physical e h a t fs)
    (q : Physical e h b u gs) : a = b ∧ t = u ∧ fs = gs := by
  induction p generalizing b u gs with
  | call start =>
    cases q with
    | call next => cases Option.some.inj (start.symm.trans next); exact ⟨rfl,rfl,rfl⟩
  | compute step =>
    cases q with
    | compute next => cases (deterministic step next).2; exact ⟨rfl,rfl,rfl⟩
    | finish => contradiction
  | finish =>
    cases q with
    | compute step => contradiction
    | finish => exact ⟨rfl,rfl,rfl⟩
  | move sub ih =>
    cases q with
    | move next => obtain ⟨rfl,rfl,rfl⟩ := ih next; exact ⟨rfl,rfl,rfl⟩
    | resume => cases sub
  | resume =>
    cases q with
    | move step => cases step
    | resume => exact ⟨rfl,rfl,rfl⟩
  | fork => cases q; exact ⟨rfl,rfl,rfl⟩
  | read p | write p | release p | observe p | rmw p | allocate p =>
    cases q
    rename_i q
    cases Option.some.inj (p.symm.trans q)
    exact ⟨rfl,rfl,rfl⟩

end Svr.Semantics.Boundary
