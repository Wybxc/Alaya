import Svr.Spec.Facts
import Svr.Spec.Sites
import Svr.Semantics.State
import LifetimeLogic.Protocol

/-! A deadline and a two-phase activation are ghost transitions at entry
to a program point. While a callee runs, the saved caller keeps its own
schedule. Resuming an edge never replays the caller's entry transitions. -/
namespace Svr.Logic
open Svr.Rust Svr.Semantics Svr.Spec LifetimeLogic

/-- The logical index is recovered from the reservation point. A complete
schedule below ensures that this lookup succeeds for every borrow. -/
def reservation (loans : Schedule) (p : Point) := loans.findIdx (·.issued == p)

private def borrow : Statement → Bool
  | .borrow .. | .borrowPrefix .. | .lendIndex .. => true
  | _ => false

private def issues (b : Body) (loans : Schedule) :=
  Sites.check (Sites.points b.cfg borrow) (loans.map Loan.issued)
    "multiple loans at reservation" "missing borrow at reservation" "borrow without compiler loan"

private def checkEndpoints (b : Body) (loans : Schedule) : Except String Unit := do
  for loan in loans do
    if loan.region.isNone then
      let some (.borrow dst src) := b.cfg.statementAt loan.issued
        | throw "missing shared copy"
      unless loan.activation.isNone && b.cfg.declarations[dst]?.any RustType.sharedRef &&
          b.cfg.declarations[src.local]?.any RustType.sharedRef do
        throw "only shared references can inherit a loan"
    unless loan.ends.all b.cfg.pointValid do throw "invalid loan or NLL endpoint"
    unless loan.ends.Nodup do throw "repeated loan endpoint"
    if let some p := loan.activation then
      unless b.cfg.pointValid p do throw "invalid loan activation"

/-- Each schedule entry identifies a borrow or shared copy. The converse also holds
for borrows in blocks that a particular execution never reaches. -/
def validateSchedule (b : Body) (loans : Schedule) : Except String Unit := do
  issues b loans
  unless loans.map Loan.id = List.range loans.length do throw "invalid compiler loan index"
  checkEndpoints b loans

/-- A physical reservation selects exactly one compiler fact. Only this
proof layer needs to recover its loan number. -/
theorem reservation_sound {b : Body} {loans : Schedule} {p h src}
    (checked : validateSchedule b loans = .ok ())
    (atPoint : b.cfg.statementAt p = some (.borrow h src)) :
    ∃ l, loans[reservation loans p]? = some l ∧ l.issued = p ∧ l.id = reservation loans p ∧
      ∀ other ∈ loans, other.issued = p → other = l := by
  cases ok : issues b loans with
  | error => simp [validateSchedule, ok, Bind.bind, Except.bind] at checked
  | ok u =>
    cases u
    have ids : loans.map Loan.id = List.range loans.length := by
      by_cases valid : loans.map Loan.id = List.range loans.length
      · exact valid
      · simp [validateSchedule, ok, valid, Bind.bind, Except.bind] at checked
    obtain ⟨unique, covers⟩ := Sites.coverage ok
    have mem := (covers p).mp (Sites.mem_points.mpr ⟨_, atPoint, rfl⟩)
    obtain ⟨l, found, point, only⟩ := Sites.lookup unique mem
    rw [List.find?_eq_getElem?_findIdx] at found
    refine ⟨l, found, point, ?_, only⟩
    obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp found
    have same := congrArg (fun xs => xs[reservation loans p]?) ids
    simpa [reservation, bound] using same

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
  | .access kind p base width => .access (kind == .read || kind == .atomic) p.holder p.offset ⟨base,width⟩
  | .reserve point h p base width shared =>
    let id := reservation loans point
    .borrow (.loan id) h p.holder p.offset ⟨base,width⟩
      (loans[id]?.any fun loan => loan.activation.isNone) shared
  | .seal h p base => .borrow (.projection h) h p.holder p.offset ⟨base,1⟩ false false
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
