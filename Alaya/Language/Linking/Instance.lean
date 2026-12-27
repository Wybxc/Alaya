import Alaya.Language.Wire

/-! A trait declares mathematical obligations. Their implementations are
ordinary proof programs, with one extra way to populate a member. A direct,
hole-free application can delegate to an *existing* rule of identical type.
This adds no rule, permission, theorem name or evidence to the environment. -/
namespace Alaya.Language

/-- Compare closed statements, including every premise, up to binder names. -/
def Law.accepts (required implementation : Law) : Bool :=
  required.params == 0 && implementation.params == 0 &&
  required.args.length == implementation.args.length &&
  required.requires.length == implementation.requires.length &&
  required.result == implementation.result &&
  required.statement == implementation.statement

private def delegatedRule (hint : Hint) : Option String := do
  let [e] := hint.proofs | none
  guard e.binders.isEmpty
  let mut name := none
  for b in e.lets do
    match b.head with
    | .rule id _ =>
      guard name.isNone
      name := some id
    | .specialize _ | .localFact _ | .premise _ | .modusPonens => pure ()
    | _ => none
  name

private def delegation : Code → Option String
  | .ret _ none hint => delegatedRule hint
  | .establish _ name _ hint (.ret _ none ret) => do
    let [e] := ret.proofs | none
    let [b] := e.lets | none
    guard (b.head == .localFact name && b.name == e.result)
    delegatedRule hint
  | _ => none

/-- Require complete coverage of the concrete trait. The authored
application still goes through normal permission checking, intent
reconciliation, kernel replay and the axiom audit. -/
def Book.instanceAssignments (book : Book) (required : List Law) :
    Except String (List (String × String)) := do
  let ids := required.map (fun r => book.moduleId ++ "::" ++ r.id)
  unless ids.Nodup && book.exports.mergeSort == ids.mergeSort &&
      book.programs.length == required.length do
    throw "link: incomplete trait implementation"
  let mut assignments := []
  for r in required, id in ids do
    let [p] := book.programs.filter (·.law.id == id)
      | throw s!"link: missing associated law {id}"
    unless r.accepts p.law do throw s!"link: wrong type for associated law {id}"
    if let some rule := delegation p.code then
      assignments := (id, rule) :: assignments
  return assignments

end Alaya.Language
