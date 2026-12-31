import Svr.Logic.Program.General
import Svr.Logic.Program.Call

/-! Calls through a user contract. Its spatial precondition and a saved
continuation are consumed by the physical push. Only the returned value and
postcondition of that execution allow the caller to resume. -/
namespace Svr.Logic.Spatial
open Svr.Semantics Svr.Rust Svr.Spec Memory LifetimeLogic Noel Ghost Jingle.Std
open scoped Noel.Logic

def projectCells {A : Type} (b : BI A) (cell : Cells A) (ids : List Nat) : Cells A :=
  fun path => match path with
    | .member .. | .buffer .. | .array .. | .allocation .. => cell path
    | .slice j => match ids[j]? with
      | none => fun _ _ => Alaya.BI.pureFact b False
      | some i => cell (.slice i)

def returned {A : Type} (b : BI A) (sg : Svr.Rust.Signature)
    (post : Values → A) (r : Values) :=
  Alaya.BI.sep b (Alaya.BI.emptyFact b (Observed sg r)) (post r)

variable [m : Model]

theorem projectCells_eq {xs : Fields} {ids : List Nat} {ys : Fields} (sel : Selects xs ids ys) :
    projectCells inferInstance (cells xs) ids = cells ys := by
  funext path a v
  cases path with
  | member | buffer | array | allocation => rfl
  | slice j =>
    cases mem : ids[j]? with
    | none =>
      have h : ys[j]? = none := by simp [sel.1,List.getElem?_eq_none_iff.mp mem]
      simp [projectCells,mem,cells,CellPath.project,h,Alaya.BI.pureFact]
    | some i => simp [projectCells,mem,cells,CellPath.project,sel.2 j i mem]

private theorem resumePost (sg : Svr.Rust.Signature) (post k : Values → SpatialProp)
    (r : Values) (obs : Observed sg r) :
    post r ∗ₙ Alaya.BI.saved inferInstance (returned inferInstance sg post) k ⊢ₙ k r :=
  Complete.trans (BI.sep_mono_left (Complete.trans BI.emp_sep.mpr (BI.sep_mono_left
    (Alaya.BI.emptyIntro inferInstance _ obs)))) (Alaya.BI.resume (returned inferInstance sg post) k r)

/-- Save the continuation when replacing one verified contract by another.
No machine step is added. The postcondition is obtained from the same run. -/
theorem Executes.adapt {scope : Scope} {fee : HeapEffect} {loans i c ps xs s} {P : SpatialProp} {K after : Values → SpatialProp}
    (run : Executes loans i c ps xs s P K scope fee) :
    Executes loans i c ps xs s (Alaya.BI.obligations inferInstance P
      (returned inferInstance i.body.cfg.signature K) after) after scope fee := by
  intro f h k gs hold roots types room limit outer protectedFields extra startState accounts E Φ stage ok kont
  refine Complete.trans (BI.sep_mono_right BI.sep_assoc.mp)
    (run f h k gs hold roots types room limit outer protectedFields _ E Φ stage ok ?_)
  intro r u trace closed keep obs retained ptr
  refine Complete.trans (BI.sep_mono_right (Complete.trans BI.sep_assoc.mpr
    (BI.sep_mono_left (resumePost _ K after r.observation obs))))
    (kont r u trace closed keep obs retained ptr)

theorem Executes.call {scope : Scope} {mode : Correctness} {effect fee : HeapEffect}
    {loans : Schedule} {i callee : Image} {c : Control} {ps qs : Permissions}
    {slot : Nat} {s : Values} {args : List Scalar} {d : Delivery} {es : Events}
    {xs : Fields} {api : Conditions SpatialProp} {K after : Values → SpatialProp}
    (p : TypedStatement loans i c ps (.call slot args d) es qs)
    (target : i.target slot = some callee) (capacity : callee.cost ≤ i.reserve)
    (sig : i.body.imports[slot]? = some callee.body.cfg.signature)
    (views : Selects i.body.cfg.signature.slices d.bases callee.body.cfg.signature.slices)
    (valid : fits (values s args) 0 callee.body.cfg.signature.inputs)
    (arity : (values s args).data.length = callee.body.cfg.signature.inputs.length)
    (provider : Conditions.Checked callee api mode effect) (covers : scope ≤ .full mode)
    (budgetOK : effect.permits fee = true)
    (next : ∀ r, Observed callee.body.cfg.signature r →
      ∃ e, continuation r d.resume = some e ∧ Continues loans i qs e xs
        (resumed i.body.fields.length s d callee.body.cfg.signature.resultWidth r) (after r) K scope fee) :
    Executes loans i c ps xs s
      (let view := projectCells inferInstance (cells xs) d.bases
       Alaya.BI.obligations inferInstance (api.pre view (values s args))
         (returned inferInstance callee.body.cfg.signature (api.post view (values s args))) after) K scope (effect.sequence fee) := by
  intro f h k gs hold roots types room limit outer protectedFields extra startState accounts E Φ stage ok kont
  have check : CallFits i.body c callee.body.cfg.signature args d := by
    simpa only [Checked,sig] using p.checked
  obtain ⟨read,lent,fields,supplies⟩ := hold.lend check
  have subset := (choose_iff.mp fields).subset
  obtain ⟨passed,selected,matched⟩ := selectTypes types views
  have selected' : chooseFields f.bases d.bases = some passed := roots.symm ▸ choose_iff.mpr selected
  let input := values s args
  let a : Boundary.Arguments := ⟨input,lent ++ passed⟩
  let sg := callee.body.cfg.signature
  have len : sg.ownedTypes.length = lent.length := by simp [sg,← supplies.types]
  have fixed : Conditions.fixed sg a = lent := by simp [Conditions.fixed,len,a]
  have bases : Conditions.bases sg a = passed := by simp [Conditions.bases,len,a]
  have accepted : Conditions.Accepts sg a := by
    refine ⟨valid,arity,?_,?_,?_⟩
    · rw [fixed]; exact supplies.types
    · rw [fixed]; exact supplies.placed
    · rw [bases]; exact matched
  let saved : Saved := ⟨i,f,d,c.registers,f.pointers i.body c,f.fields⟩
  let suspended := (⟨loans,qs⟩ : Account) :: gs
  obtain ⟨schedule,checked,initial,childFee,funded,run⟩ := provider.runs
  have available := room.mono (Nat.le_refl _) (effect.sequence_left fee)
  have budget := available.room.mono capacity
  obtain ⟨g,t,entry,roots',ready⟩ := enterWith passed provider.layout
    (budget.mono (Nat.le_add_right _ _)) supplies valid
  have startExec : start callee h (lent ++ passed) input (saved :: k) =
      some ⟨running callee callee.body.entry g (saved :: k),t⟩ := by
    simp [start,input,entry]
  have push := p.actual (k := k) (events := es) hold (d := ⟨running callee callee.body.entry g
      (saved :: k),t⟩) (by
    unfold saved input at startExec
    simp [Semantics.advance,target,fields,read,selected',startExec,saved])
  have auth := Authorized.push (gs := gs) (p.covers.atPoint p.permits hold)
    checked initial startExec
  obtain ⟨rest,entered,returnedFields⟩ := protectedFields.push hold.ready subset ready
  let post := api.post (cells passed) input
  let continuationFrame := Alaya.BI.saved inferInstance (returned inferInstance sg post) after
  have child := run a accepted
  rw [bases] at child
  rw [projectCells_eq selected]
  refine authorizedStep push auth (fun _ => Piece.valid_single.mp) (enterChange limit (List.Subset.trans subset protectedFields.visible) ready) _ ?_
  intro substep pushed
  refine Complete.trans (BI.sep_mono_right BI.sep_assoc.mp)
    (child g t (saved :: k) suspended ready.holds roots' matched (available.enter capacity funded ready)
      _ _ entered (continuationFrame ∗ₙ extra) E Φ substep (covers (scope.down ok pushed)) ?_)
  intro r u trace restored keep obs retained ptr
  obtain ⟨e,choice,live,more,go⟩ := next r.observation obs
  obtain ⟨same,preserved⟩ := returnedFields keep
  have returnedHeap := Completed.exit restored funded ready
  change Retained sg (borrowed callee.body g) u r.observation at retained
  rw [show borrowed callee.body g = lent from ready.borrowed] at retained ptr
  obtain ⟨v,write,hold',unchanged,shape⟩ := hold.resumeOn check (resume_member choice)
    fields retained same obs.1 obs.2.1
  have deliver : DeliveryFits i.body sg d := check.2.2.2.2.2.2.2.2.1
  obtain ⟨_,route,installed⟩ := deliver.deliver hold.placed hold.types
    (choose_iff.mp fields) supplies.ready ptr choice
  have resume : Step ⟨.returning r (saved :: k),u⟩ e.events ⟨running i e.target f k,v⟩ := by
    simp [Step,step,saved,route,installed,write,follow,carry_eq,running]
  have restore := Authorized.resume (loans := loans) (k := k) (gs := gs) (i := i)
    (c := c) (delivery := d) (r := r) (h := u) (d := e.target) (more.observe (observeCells v f))
  have frozen := preserved.trans (.of_keeps unchanged protectedFields.apart)
  have active := Memory.shape_active shape
  have memory : EffectBound effect h h v :=
    ⟨fun eq => active.trans (returnedHeap.stable eq),
     fun z => (Subactive.of_eq active).trans (returnedHeap.subset z),
     by rw [active_high active]; exact returnedHeap.growth,
     fun z => by rw [Memory.shape_length shape]; exact returnedHeap.history z⟩
  refine authorizedStep resume restore (fun _ => Piece.valid_single.mp)
    (protectedFields.resumeChange g unchanged active) _ ?_
  intro tail resumedAt
  refine Complete.trans (BI.sep_mono_right (Complete.trans BI.sep_assoc.mpr
    (BI.sep_mono_left (resumePost sg post after r.observation obs))))
    (go f v k gs hold' roots types (room.resume memory budgetOK) limit outer
      (protectedFields.advance frozen) extra E Φ tail ⟨substep,scope.down ok pushed,resumedAt⟩ ?_)
  intro out z steps closed preserved' bounds result pointer
  exact Complete.trans (kont out z (.cons push auth (trace.trans (.cons resume restore steps)))
    (Completed.call closed memory) (frozen.trans preserved') bounds result pointer)
    (Complete.trans (Stage.down pushed) (Stage.down resumedAt))

run_meta Alaya.Language.audit [``Executes.call, ``Executes.adapt]
end Svr.Logic.Spatial
