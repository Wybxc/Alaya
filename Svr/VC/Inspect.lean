import Svr.VC.Point

/-! Each row checks one instruction at its actual program point. No other
row can supply the destination, operands or proof site of that instruction. -/
namespace Svr.VC
open Svr.Rust Svr.Semantics Svr.Logic LifetimeLogic

structure Source where
  body : Body
  proofs : List Svr.Spec.ProofSite
  deriving Lean.ToExpr

def Source.pointValid (t : Source) (p : Point) : Bool :=
  match t.body.cfg.blocks[p.block]? with
  | some b => p.statement ≤ b.statements.length
  | none => false

def Source.statement (t : Source) (p : Point) : Option Statement := do
  let b ← t.body.cfg.blocks[p.block]?
  b.statements[p.statement]?

def Source.validate (t : Source) : Except String Unit := do
  if t.body.cfg.blocks.isEmpty then throw "missing entry block"
  for b in t.body.cfg.blocks, i in [:t.body.cfg.blocks.length] do
    for n in b.terminator.successors do
      if n ≥ t.body.cfg.blocks.length then throw s!"unknown basic block bb{n}"
    for stmt in b.statements, j in [:b.statements.length] do
      let p : Point := ⟨i,j⟩
      match stmt with
      | .marker k =>
        let some script := t.proofs[k]? | throw "missing proof script"
        unless script.point == p do throw "detached proof marker"
      | .borrow k .. =>
        let some loan := t.body.cfg.loans[k]? | throw "borrow without compiler loan"
        unless loan.issued == p do throw "missing borrow at reservation"
      | _ => pure ()
  let sig := t.body.cfg.layout
  for r in sig.roots do
    unless r.holder > 0 && r.width > 0 && r.base + r.width ≤ sig.inputs.length do
      throw "invalid input loan"
  let tail := sig.tail
  if tail.length > sig.outputs.length ||
      tail.filterMap (sig.inputs[·]?) != sig.outputs.drop sig.resultWidth then
    throw "invalid final-value layout"
  if sig.returnsRef then
    let [r] := sig.roots | throw "expected a unique returned owner"
    unless sig.resultWidth == 1 && sig.outputs.head? == some ⟨0, r.width - 1⟩ do
      throw "invalid returned projection"
    let owner := (sig.inputs.drop r.base).take r.width
    unless owner.all (fun ty => some ty == owner.head?) do
      throw "incompatible fields in returned owner"
  for loan in t.body.cfg.loans, i in [:t.body.cfg.loans.length] do
    unless loan.id == i && loan.ends.all t.pointValid do throw "invalid loan or NLL endpoint"
    let some (.borrow index ..) := t.statement loan.issued | throw "missing borrow at reservation"
    unless index == i do throw "reservation does not match loan"
    unless loan.ends.Nodup do throw "repeated loan endpoint"
    if let some p := loan.activation then
      unless t.pointValid p do throw "invalid loan activation"
  for script in t.proofs, i in [:t.proofs.length] do
    let some (.marker index) := t.statement script.point | throw "detached proof marker"
    unless index == i && !script.steps.isEmpty do throw "missing or ambiguous proof script"
  let _ ← replay [] (acquire t.body)
  return ()

/-- Successors are in source case order followed by the default, or in
field order for a returned reference. -/
def edges : Action → List Edge
  | .fault | .ret .. => []
  | .assign _ _ _ e | .guard _ e | .jump e | .marker _ e => [e]
  | .switch _ cases other => cases.map Prod.snd ++ [other]
  | .call _ _ d =>
    match d.resume with
    | .direct e => [e]
    | .select cases => cases.map Prod.snd

structure Inspection where
  action : Action
  events : Events
  after : Frame
  steps : Steps
  deriving Lean.ToExpr

def exitOK (b : Body) (ps : Permissions) : Action → Prop
  | .ret .. => Returned b.cfg.layout ps
  | _ => True

instance (b : Body) (ps : Permissions) (a : Action) : Decidable (exitOK b ps a) := by
  cases a <;> simp only [exitOK] <;> infer_instance

def inspect (u : Source) (site : Site) : Except String Inspection := do
  unless Covers u.body site.control site.frame.live do
    throw "runtime references disagree with the capability graph"
  let (a, events) ← fetch u.body site.control
  let after ← replayEvents u.body.slots.length site.frame events
  unless exitOK u.body after.live a do
    throw (if u.body.cfg.layout.returnsRef then "unrelated live loan on return"
      else "unresolved local loan at return")
  let proof ← mark u.proofs u.body after site.control.pc a
  return ⟨a,events,after,proof⟩

structure Matches (b : Body) (site : Site) (row : Inspection) : Prop where
  covers : Covers b site.control site.frame.live
  fetched : fetch b site.control = .ok (row.action,row.events)
  permitted : Permits site.frame.live row.events row.after.live
  returned : exitOK b row.after.live row.action

theorem inspect_sound {u : Source} {site : Site} {row : Inspection}
    (ok : inspect u site = .ok row) : Matches u.body site row := by
  by_cases cov : Covers u.body site.control site.frame.live
  · cases found : fetch u.body site.control with
    | error => simp [inspect, cov, found, Bind.bind, Except.bind] at ok
    | ok pair =>
      rcases pair with ⟨a, es⟩
      cases replayed : replayEvents u.body.slots.length site.frame es with
      | error =>
        simp [inspect, cov, found, replayed, Bind.bind, Except.bind] at ok
      | ok f =>
        by_cases returned : exitOK u.body f.live a
        · cases marked : mark u.proofs u.body f site.control.pc a with
          | error =>
            simp [inspect, cov, found, replayed, returned, marked, Bind.bind, Except.bind] at ok
          | ok steps =>
            simp [inspect, cov, found, replayed, returned, marked, Bind.bind, Except.bind,
              Pure.pure, Except.pure] at ok
            subst row
            exact ⟨cov, found, replayEvents_sound replayed, returned⟩
        · simp [inspect, cov, found, replayed, returned, Bind.bind, Except.bind, Pure.pure,
            Except.pure] at ok
  · simp [inspect, cov, Bind.bind, Except.bind] at ok

end Svr.VC
