import Svr.Proof.Branches

/-! A checked location for a local edit. A source position alone
does not establish a frame. Each descent here returns the frame
and a proof that inserting the old body restores the original code. -/
namespace Svr.Proofs.Intent
open Alaya

structure Location (r : Registry) (outer : Reader Code) (source : Code) where
  fuel : Nat
  scope : Context
  body : Code
  plug : Code → Code
  restore : plug body = source
  frame : Frame outer plug (walk r fuel scope none)

namespace Location

variable {r : Registry} {outer : Reader Code} {source : Code}

def inside (here : Location r outer source)
    (inner : Location r (walk r here.fuel here.scope none) here.body) :
    Location r outer source where
  fuel := inner.fuel
  scope := inner.scope
  body := inner.body
  plug := here.plug ∘ inner.plug
  restore := (congrArg here.plug inner.restore).trans here.restore
  frame := here.frame.trans inner.frame

private structure Part (label : String) (arms : Arms) where
  left : Arms
  right : Arms
  arity : Nat
  name : String
  body : Code
  split : left ++ (label, arity, name, body) :: right = arms

private def select (label : String) : (arms : Arms) → Except String (Part label arms)
  | [] => .error s!"no branch {label}"
  | (l,k,n,b) :: rest =>
    if h : l = label then
      .ok ⟨[],rest,k,n,b,by rw [h]; rfl⟩
    else do
      let p ← select label rest
      return ⟨(l,k,n,b) :: p.left, p.right, p.arity, p.name, p.body,
        by simp only [List.cons_append, p.split]⟩

private def atArm {label : String} {arms : Arms} (p : Part label arms)
    (site : Site) (mode : Split) (fuel : Nat) (setup : Except String CaseScope)
    (ready : Frame outer
      (Frame.insert p.left p.right label p.arity p.name site mode)
      (Frame.armAt setup (walk r fuel) label p.arity p.name)) :
    Except String (Location r outer (.eliminate site mode arms)) :=
  match setup with
  | .error e => .error e
  | .ok cases =>
    match q : cases.child label p.arity p.name with
    | .error e => .error e
    | .ok child =>
      .ok ⟨fuel,child,p.body,Frame.insert p.left p.right label p.arity p.name site mode,
        congrArg (Code.eliminate site mode) p.split,
        ready.trans (Frame.opened cases (walk r fuel) label p.arity p.name rfl q)⟩

/-- Follow a named branch in an ordinary match or a registered cover. -/
def branch (r : Registry) (fuel : Nat) (g : Context) (label : String) :
    (body : Code) → Except String (Location r (walk r (fuel + 1) g none) body)
  | .eliminate site mode arms => do
    let p ← select label arms
    atArm p site mode fuel _ (Frame.branch p.left p.right label p.arity p.name
      r fuel g none site mode)
  | _ => .error "expected a match"

/-- At the entrance to a recursive proof, the selected constructor
determines both the telescope and the available recursive instances. -/
def induction (r : Registry) (fuel : Nat) (g : Context) (d : Law) (label : String) :
    (body : Code) → Except String (Location r (enter (walk r (fuel + 1)) g d) body)
  | .eliminate site (.value (.var j)) arms =>
    match key : d.decreases with
    | none => .error "expected a decreasing parameter"
    | some i =>
      if subject : i + j + 1 == d.args.length then do
        let p ← select label arms
        atArm p site (.value (.var j)) fuel _ (Frame.structural p.left p.right label
          p.arity p.name r fuel g site d i j key subject)
      else .error "wrong decreasing parameter"
  | _ => .error "expected a structural match"

/-- Move through one fixed instruction. An invalid prefix is never
made valid by the focused proof. The policy is enforced by the frame. -/
def continuation (r : Registry) (fuel : Nat) (g : Context) :
    (body : Code) → Except String (Location r (walk r (fuel + 1) g none) body)
  | .restrict site ids rest =>
    .ok ⟨fuel, _, rest, Code.restrict site ids, rfl, Frame.underPolicy r fuel g none site ids⟩
  | .invoke site name call hint rest =>
    match h : callScope r g site name call hint with
    | .error e => .error e
    | .ok scope =>
      .ok ⟨fuel, scope.child, rest, Code.invoke site name call hint, rfl,
        Frame.afterCall name r fuel g none site call hint scope h⟩
  | .letE site e rest =>
    match h : fill g.terms 0 e with
    | .error e => .error e
    | .ok value =>
      .ok ⟨fuel, _, rest, Code.letE site e, rfl, Frame.afterLet r fuel g none site e value h⟩
  | .establish site name p hint rest =>
    if single : hint.proofs.length ≤ 1 then
      match h : fill g.terms 0 p with
      | .error e => .error e
      | .ok prop =>
        .ok ⟨fuel, _, rest, Code.establish site name p hint, rfl,
          Frame.afterFact r fuel g none site name p prop hint single h⟩
    else .error "expected at most one proof"
  | .unpack site name p hint rest =>
    if single : hint.proofs.length = 1 then
      match h : fill g.terms 0 p with
      | .error e => .error e
      | .ok package =>
        match q : quantified "Exists" package with
        | .error e => .error e
        | .ok (ty, post) =>
          .ok ⟨fuel, _, rest, Code.unpack site name p hint, rfl,
            Frame.afterPackage r fuel g none site name p package post ty hint single h q⟩
    else .error "expected one package"
  | _ => .error "expected a continuation"

inductive Turn where
  | next
  | arm (label : String)

private def step (r : Registry) (g : Context) (body : Code) (move : Turn) :
    (fuel : Nat) → Except String (Location r (walk r fuel g none) body)
  | 0 => .error "empty traversal budget"
  | n+1 => match move with
    | .next => continuation r n g body
    | .arm label => branch r n g label body

/-- A path is an untrusted request. A successful result contains a
proof for this exact source and the fixed interpretation of the program. -/
def descend (here : Location r outer source) : List Turn → Except String (Location r outer source)
  | [] => .ok here
  | move :: tail => do
    let next ← step r here.scope here.body move here.fuel
    descend (here.inside next) tail

def start (p : Program) : Context := {path := p.law.id, params := p.law.params}

abbrev InProgram (r : Registry) (p : Program) :=
  Location r (enter (walk r 2048) (start p) p.law) p.code

def find (r : Registry) (p : Program) (turns : List Turn) :
    Except String (InProgram r p) :=
  match structural : p.law.decreases with
  | none =>
    match ready : (({start p with recursive := none} : Context).bind
        (p.law.args.map Prod.snd)).beginLaw p.law with
    | .error err => .error err
    | .ok g =>
      let root : InProgram r p :=
        ⟨2048, g, p.code, id, rfl, Frame.ordinary r 2048 (start p) p.law structural g ready⟩
      descend root turns
  | some _ =>
    match turns with
    | .arm label :: rest => do
      let first ← induction r 2047 (start p) p.law label p.code
      descend first rest
    | _ => .error "select a constructor at the structural match"

variable {p : Program}

def install (a : InProgram r p) (new : Code) : Program := {p with code := a.plug new}

theorem recover (a : InProgram r p) : install a a.body = p := by
  simp [install, a.restore]

theorem program (a : InProgram r p) (closed : r.ambient = {})
    (opens : ∀ x, Frame.opens (a.plug x)) :
    Frame (schedule r) (install a) (walk r a.fuel a.scope none) :=
  Frame.program r p.site p.law closed opens a.frame

end Location
end Svr.Proofs.Intent
