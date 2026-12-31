import Svr.VC.Point
import Svr.Logic.Program.Frame
import Svr.Spec.Sites

/-! Each row checks one instruction at its actual program point. No other
row can supply the destination, operands or proof site of that instruction. -/
namespace Svr.VC
open Svr.Rust Svr.Semantics Svr.Logic Svr.Spec LifetimeLogic

structure Source where
  body : Body
  loans : Svr.Spec.Schedule
  proofs : List Svr.Spec.ProofSite
  deriving Lean.ToExpr

private def Source.validateBody (t : Source) : Except String Unit := do
  if t.body.cfg.blocks.isEmpty then throw "missing entry block"
  validateStorage t.body.cfg
  for b in t.body.cfg.blocks do
    for n in b.terminator.successors do
      if n ≥ t.body.cfg.blocks.length then throw s!"unknown basic block bb{n}"
  let sig := t.body.cfg.signature
  unless t.body.cfg.declarations.all RustType.valid do throw "invalid Rust type or physical layout"
  unless sig.observable && t.body.cfg.locals.all RustType.localType do
    throw "unsupported type in scalar observation"
  for r in sig.roots do
    unless r.holder > 0 && r.width > 0 && r.base + r.width ≤ sig.inputs.length do
      throw "invalid input loan"
  let tail := sig.tail
  if tail.length > sig.outputs.length ||
      tail.filterMap (sig.inputs[·]?) != sig.outputs.drop sig.resultWidth then
    throw "invalid final-value layout"
  if sig.returnsRef then
    let [r] := sig.roots | throw "expected a unique returned owner"
    unless sig.resultWidth == 1 && sig.outputs.head? == some (.index r.width) do
      throw "invalid returned projection"
    let owner := (sig.inputs.drop r.base).take r.width
    let [ty] := sig.result.target.scalars | throw "expected a scalar loan result"
    if ty.layout.size == 0 && sig.projections.length > 1 then
      throw "multiple zero-sized return projections may have the same pointer"
    if sig.projections.isEmpty || !sig.projections.all (fun i => owner[i]? == some ty) then
      throw "no compatible returned field"
  for script in t.proofs do
    if script.steps.isEmpty && script.call.isNone && script.predicate.isNone then throw "missing proof script"
  let _ ← replay [] (acquire t.body)
  return ()

private def marker : Statement → Bool
  | .marker => true
  | _ => false

private def Source.markers (t : Source) :=
  Sites.check (Sites.points t.body.cfg marker) (t.proofs.map ProofSite.point)
    "ambiguous proof script" "detached proof marker" "missing proof script"

def Source.validate (t : Source) : Except String Unit := do
  validateSchedule t.body t.loans
  unless Svr.Logic.Memory.WellFormed t.body do throw "invalid or unrepresentable Rust layout"
  t.markers
  t.validateBody

theorem Source.checkedSchedule {t : Source} (h : t.validate = .ok ()) :
    validateSchedule t.body t.loans = .ok () := by
  cases ok : validateSchedule t.body t.loans with
  | ok => rfl
  | error => simp [Source.validate, ok, Bind.bind, Except.bind] at h

theorem Source.checkedLayout {t : Source} (h : t.validate = .ok ()) :
    Svr.Logic.Memory.WellFormed t.body := by
  have valid := Source.checkedSchedule h
  by_cases native : Svr.Logic.Memory.WellFormed t.body
  · exact native
  · simp [Source.validate, valid, native, Bind.bind, Except.bind] at h

/-- Every original marker selects a single submitted script. -/
theorem Source.scriptAt {t : Source} {p : Point} (h : t.validate = .ok ())
    (atPoint : t.body.cfg.statementAt p = some .marker) :
    ∃ script, t.proofs.find? (·.point == p) = some script ∧ script.point = p ∧
      ∀ other ∈ t.proofs, other.point = p → other = script := by
  have checked : t.markers = .ok () := by
    cases ok : t.markers with
    | ok => rfl
    | error =>
      simp [Source.validate, Source.checkedSchedule h, ite_eq_left (Source.checkedLayout h), ok,
        Bind.bind, Except.bind] at h
  obtain ⟨unique, covers⟩ := Sites.coverage checked
  exact Sites.lookup unique ((covers p).mp (Sites.mem_points.mpr ⟨_, atPoint, rfl⟩))

/-- Successors are in source case order followed by the default, or in
field order for a returned reference. -/
def edges : Action → List Edge
  | .fault | .ret .. => []
  | .allocArray _ _ _ e | .freeArray _ _ _ e | .copyArray _ _ _ _ e => [e]
  | .formIndex _ _ _ _ e => [e]
  | .allocate _ _ _ e | .release _ _ _ e | .loadIndex _ _ e | .storeIndex _ _ e => [e]
  | .rmw _ _ _ _ _ e | .assign _ _ _ e | .clear _ _ e | .guard _ e | .jump e => [e]
  | .switch _ cases other => cases.map Prod.snd ++ [other]
  | .call _ _ d => continuations d.resume

structure Inspection where
  action : Action
  events : Events
  after : Permissions
  marks : Marks
  view : Option Spatial.Partition := none
  deriving Lean.ToExpr

def exitOK (b : Body) (ps : Permissions) : Action → Prop
  | .ret .. => Returned b.cfg.signature ps
  | _ => True

instance (b : Body) (ps : Permissions) (a : Action) : Decidable (exitOK b ps a) := by
  cases a <;> simp only [exitOK] <;> infer_instance

private def inspectPoint (u : Source) (site : Site) : Except String Inspection := do
  unless Covers u.loans u.body site.control site.live do
    throw "runtime references disagree with the capability graph"
  let (a, events) ← fetch u.body site.control
  let after ← replayEvents site.live (auditStep u.loans site.control.pc events)
  unless exitOK u.body after a do
    throw (if u.body.cfg.signature.returnsRef then "unrelated live loan on return"
      else "unresolved local loan at return")
  let proof ← mark u.proofs u.body after site.control
  return ⟨a,events,after,proof,none⟩

private structure CheckedPoint (u : Source) (site : Site) (row : Inspection) : Prop where
  covers : Covers u.loans u.body site.control site.live
  fetched : fetch u.body site.control = .ok (row.action,row.events)
  permitted : Permits site.live (auditStep u.loans site.control.pc row.events) row.after
  returned : exitOK u.body row.after row.action

private theorem point_sound {u : Source} {site : Site} {row : Inspection}
    (ok : inspectPoint u site = .ok row) : CheckedPoint u site row := by
  by_cases cov : Covers u.loans u.body site.control site.live
  · cases found : fetch u.body site.control with
    | error => simp [inspectPoint, cov, found, Bind.bind, Except.bind] at ok
    | ok pair =>
      rcases pair with ⟨a, es⟩
      cases replayed : replayEvents site.live (auditStep u.loans site.control.pc es) with
      | error =>
        simp [inspectPoint, cov, found, replayed, Bind.bind, Except.bind] at ok
      | ok f =>
        by_cases returned : exitOK u.body f a
        · cases marked : mark u.proofs u.body f site.control with
          | error =>
            simp [inspectPoint, cov, found, replayed, returned, marked, Bind.bind, Except.bind] at ok
          | ok steps =>
            simp [inspectPoint, cov, found, replayed, returned, marked, Bind.bind, Except.bind,
              Pure.pure, Except.pure] at ok
            subst row
            exact ⟨cov, found, replayEvents_sound replayed, returned⟩
        · simp [inspectPoint, cov, found, replayed, returned, Bind.bind, Except.bind, Pure.pure,
            Except.pure] at ok
  · simp [inspectPoint, cov, Bind.bind, Except.bind] at ok

/-- Match the authored selection against the actual call, after MIR has
installed the argument reborrows. A returned occurrence is fresh even
when its address and scalar value are unchanged. -/
private def partition (u : Source) (c : Control) (a : Action) :
    Except String (Option Spatial.Partition) := do
  let .call slot _ d := a | return none
  let scripts := u.proofs.filterMap fun s =>
    if s.point.block == c.pc.block then s.call else none
  if scripts.isEmpty then return none
  let [request] := scripts | throw "multiple proofs for one call"
  unless request.slot == slot do throw "apply_spec selected a different callee"
  let ids ← request.places.mapM fun p => do
    let (.slot i,_) ← (readExpr (id : Op → Op) u.body c.refs (.read p)).run {storage := c.storage}
      | throw "expected a scalar field in resources"
    return i
  unless ids.Nodup do throw "aliased fields in resources"
  let take := request.inputs
  unless !take.isEmpty && take.Nodup do throw "apply_spec requires distinct spatial inputs"
  let some lent := take.mapM (ids[·]?) | throw "spatial input out of scope"
  unless lent == d.loans do throw "apply_spec inputs do not match the lent fields in ABI order"
  let remaining := (List.range ids.length).filter (!take.contains ·)
  let expected := remaining ++ List.range' ids.length lent.length
  unless request.returned.Nodup && request.returned.length == expected.length &&
      request.returned.all expected.contains do
    throw "frame must restore each fresh result and each retained field exactly once"
  let kept := remaining.filterMap (ids[·]?)
  return some ⟨lent,kept⟩

def validView (b : Body) (c : Control) (a : Action) (view : Option Spatial.Partition) : Prop :=
  match a with
  | .call _ _ d => match view with
    | none => True
    | some part => part.Fits b c d
  | _ => view.isNone = true

instance (b c a view) : Decidable (validView b c a view) := by
  cases a <;> cases view <;> unfold validView <;> infer_instance

def inspect (u : Source) (site : Site) : Except String Inspection := do
  let row ← inspectPoint u site
  unless Checked u.body site.control row.action do
    throw "invalid field access, storage transition or call signature"
  let view ← partition u site.control row.action
  unless validView u.body site.control row.action view ∧
      Supported u.body site.control row.marks.steps do
    throw "expected initialized, disjoint, positive-width frame fields"
  return {row with view}

structure Matches (u : Source) (site : Site) (row : Inspection) : Prop where
  instruction : ∀ i : Image, i.body = u.body → TypedStatement u.loans i site.control site.live
    row.action row.events row.after
  returned : exitOK u.body row.after row.action
  valid : validView u.body site.control row.action row.view
  supported : Supported u.body site.control row.marks.steps

theorem inspect_sound {u : Source} {site : Site} {row : Inspection}
    (ok : inspect u site = .ok row) : Matches u site row := by
  cases found : inspectPoint u site with
  | error => simp [inspect, found, Bind.bind, Except.bind] at ok
  | ok info =>
    by_cases check : Checked u.body site.control info.action
    · cases selected : partition u site.control info.action with
      | error => simp [inspect,found,check,selected,Bind.bind,Except.bind] at ok
      | ok view =>
        by_cases valid : validView u.body site.control info.action view ∧
            Supported u.body site.control info.marks.steps
        · simp [inspect,found,check,selected,valid,Bind.bind,Except.bind,Pure.pure,Except.pure] at ok
          subst row
          have a := point_sound found
          refine ⟨?_,a.returned,valid.1,valid.2⟩
          intro i body
          exact ⟨by rw [body]; exact a.covers, by rw [body]; exact a.fetched,
            a.permitted, by rw [body]; exact check⟩
        · simp [inspect,found,check,selected,valid,Bind.bind,Except.bind,Pure.pure,Except.pure] at ok
    · simp [inspect,found,check,Bind.bind,Except.bind,Pure.pure,Except.pure] at ok

end Svr.VC
