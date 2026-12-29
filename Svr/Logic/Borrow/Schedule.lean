import Svr.Spec.Facts
import Svr.Semantics.State
import LifetimeLogic.Protocol

/-! A deadline and a two-phase activation are ghost transitions at entry
to a program point. While a callee runs, the saved caller keeps its own
schedule. Resuming an edge never replays the caller's entry transitions. -/
namespace Svr.Logic
open Svr.Rust Svr.Semantics Svr.Spec LifetimeLogic

/-- Check both directions. Every borrow has exactly one matching issue
point and every schedule entry names a real instruction of this body.
Whether a request is legal on a particular path is a separate obligation. -/
def validateSchedule (b : Body) (loans : Schedule) : Except String Unit := do
  for block in b.cfg.blocks, i in [:b.cfg.blocks.length] do
    for stmt in block.statements, j in [:block.statements.length] do
      if let .borrow k .. := stmt then
        let some loan := loans[k]? | throw "borrow without compiler loan"
        unless loan.issued == ⟨i,j⟩ do throw "missing borrow at reservation"
  for loan in loans, i in [:loans.length] do
    unless loan.id == i && loan.ends.all b.cfg.pointValid do throw "invalid loan or NLL endpoint"
    let some (.borrow index ..) := b.cfg.statementAt loan.issued | throw "missing borrow at reservation"
    unless index == i do throw "reservation does not match loan"
    unless loan.ends.Nodup do throw "repeated loan endpoint"
    if let some p := loan.activation then
      unless b.cfg.pointValid p do throw "invalid loan activation"

inductive Notice where
  | expire (ids : List Nat)
  | perform (op : Operation)

abbrev Notices := List Notice

def operations (ps : Permissions) : Notice → List Operation
  | .expire ids => (Permissions.ending ps ids).map Operation.release
  | .perform op => [op]

def enter (loans : Schedule) (pc : Point) : Notices :=
  let ends := (loans.filter (·.ends.contains pc)).map (·.id)
  let begin := if ends.isEmpty then [] else [Notice.expire ends]
  begin ++ loans.filterMap fun loan =>
    if loan.activation == some pc then some (.perform (.activate loan.id)) else none

def request (loans : Schedule) : Event → Operation
  | .access kind p base width => .access (kind == .read) p.holder p.offset ⟨base,width⟩
  | .reserve id h p base width =>
    .borrow (.loan id) h p.holder p.offset ⟨base,width⟩
      (loans[id]?.any fun loan => loan.activation.isNone)
  | .seal h p base => .borrow (.projection h) h p.holder p.offset ⟨base,1⟩ false
  | .recover src dst => .recover src dst
  | .transfer src dst i => .move src dst (i.map (⟨·,1⟩))

def requests (loans : Schedule) (es : Events) : Notices :=
  es.map fun e => .perform (request loans e)

def auditStep (loans : Schedule) (pc : Point) (es : Events) : Notices :=
  enter loans pc ++ requests loans es

theorem auditStep_append (loans : Schedule) (pc : Point) (es more : Events) :
    auditStep loans pc (es ++ more) = auditStep loans pc es ++ requests loans more := by
  simp [auditStep, requests]

end Svr.Logic
