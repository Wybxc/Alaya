import Svr.VC.Rules
import Alaya.Language.Audit

/-! Adequacy of a plan is proved by induction over its dependency order.
Switch arms and returned projections have the same coverage rule. Calls
push an actual frame and splice in the provider's checked steps. -/
namespace Svr.VC
open Svr.Rust Svr.Semantics Svr.Logic Svr.Spec Svr.Link LifetimeLogic

private def Reaches (loans : Schedule) (i : Image) (c : Control) (ps : Permissions) (s : Store) (K : Store → Prop) :=
  ∃ r, K r ∧ ∀ k gs, Audited (.running i c s k) (⟨loans,ps⟩ :: gs) (.returning r k) gs

private def Delivers (loans : Schedule) (i : Image) (ps : Permissions) (e : Edge) (s : Store) (K : Store → Prop) :=
  ∃ qs, Permits ps (requests loans e.events) qs ∧ Reaches loans i e.target qs s K

private inductive Ready (loans : Schedule) (i : Image) (ps : Permissions) : List Edge → List Demand → Prop where
  | nil : Ready loans i ps [] []
  | cons {e es d ds} :
      (∀ s K, d s K → Delivers loans i ps e s K) → Ready loans i ps es ds → Ready loans i ps (e :: es) (d :: ds)

variable {loans : Schedule} {i : Image} {ps : Permissions} {ds : List Demand} {s : Store} {K : Store → Prop}

private theorem direct {e : Edge} (ready : Ready loans i ps [e] ds) (h : first ds s K) :
    Delivers loans i ps e s K := by
  cases ready with
  | cons go _ => exact go s K h

private theorem selected {key : Int} {cases : List (Int × Edge)} {other : Option Edge}
    (ready : Ready loans i ps (cases.map Prod.snd ++ other.toList) ds)
    (h : casesWP key (cases.map Prod.fst) ds s K) :
    ∃ e, Semantics.select key cases other = some e ∧ Delivers loans i ps e s K := by
  induction cases generalizing ds with
  | nil =>
    cases other with
    | none => cases ready; exact False.elim h
    | some e => exact ⟨e, rfl, direct ready h⟩
  | cons pair cases ih =>
    rcases pair with ⟨v,e⟩
    cases ready with
    | cons go rest =>
      by_cases equal : key = v
      · exact ⟨e, by simp [Semantics.select, equal], go s K (h.1 equal)⟩
      · obtain ⟨next, chosen, after⟩ := ih rest (h.2 equal)
        exact ⟨next, by simpa [Semantics.select, equal] using chosen, after⟩

private theorem delivery {slot : Nat} {args : List Scalar} {d : Delivery} {out : Store}
    (ready : Ready loans i ps (edges (.call slot args d)) ds)
    (h : resumeWP d ds s K out) :
    ∃ e, d.resume.choose out = some e ∧ Delivers loans i ps e (publish out s d.writes) K := by
  rcases d with ⟨writes, resume⟩
  cases resume with
  | direct e => exact ⟨e, rfl, direct ready h⟩
  | select cases =>
    have ready' : Ready loans i ps (cases.map Prod.snd ++ (none : Option Edge).toList) ds := by
      simpa only [edges, Option.toList, List.append_nil] using ready
    exact selected (key := out 0) ready' h

variable {c : Control} {es : Events} {a : Action} {qs : Permissions}

private theorem actual {k : Stack} {next : Config} {events : Events}
    (found : fetch i.body c = .ok (a,es))
    (move : advance i s k es a = some (events,next)) :
    Step (.running i c s k) events next := by
  simp only [Step, step, found, Except.toOption]
  exact move

private theorem localStep {e : Edge} {t : Store}
    (cov : Covers i.body c ps) (found : fetch i.body c = .ok (a,es))
    (allow : Permits ps (auditStep loans c.pc es) qs)
    (move : ∀ k, advance i s k es a = follow es i t k e)
    (after : Delivers loans i qs e t K) : Reaches loans i c ps s K := by
  obtain ⟨rs, more, r, post, tail⟩ := after
  refine ⟨r, post, fun k gs => ?_⟩
  have combined : Permits ps (auditStep loans c.pc (es ++ e.events)) rs := by
    rw [auditStep_append]
    exact allow.append more
  exact .cons (actual found (move k)) (.localStep (cov.atPoint combined s)) (tail k gs)

private theorem callStep {lib : Interface} {slot : Nat} {args : List Scalar} {d : Delivery}
    (linked : Linked lib i.targets) (slots : i.body.imports = lib.map PublicSpec.layout)
    (cov : Covers i.body c ps)
    (found : fetch i.body c = .ok (.call slot args d,es))
    (allow : Permits ps (auditStep loans c.pc es) qs) (ready : Ready loans i qs (edges (.call slot args d)) ds)
    (h : actionWP lib ds s K (.call slot args d)) : Reaches loans i c ps s K := by
  rw [actionWP] at h
  cases get : lib[slot]? with
  | none => rw [get] at h; exact False.elim h
  | some api =>
    rw [get] at h
    obtain ⟨callee, target, provides⟩ := linked.lookup get
    have arity := fetch_compatible found
    simp only [Action.compatible, slots, List.getElem?_map, get, Option.map_some, Option.some.injEq] at arity
    have fields := materialize_return (xs := args) (s := s) provides.inputs arity.symm h.1.1
    obtain ⟨out, execution, ok⟩ := provides.execute _ h.1
    obtain ⟨e, choice, rs, more, r, post, tail⟩ :=
      delivery (slot := slot) (args := args) (d := d) ready (h.2 out ok)
    refine ⟨r, post, fun k gs => ?_⟩
    obtain ⟨schedule, checked, trace⟩ := execution.audited
    let saved : Saved := ⟨i,s,d⟩
    have push : Step (.running i c s k) es (start callee (values s args) (saved :: k)) :=
      actual found (by simp [advance, target, saved, provides.layout, fields])
    have pop : Step (.returning out (saved :: k)) e.events
        (.running i e.target (publish out s d.writes) k) := by
      simp [Step, step, saved, choice, follow]
    exact .cons push (.push (cov.atPoint allow s) checked execution.initial)
      ((trace (saved :: k) (⟨loans,qs⟩ :: gs)).trans
        (.cons pop (.resume (more.observe _)) (tail k gs)))

private theorem action_sound {lib : Interface}
    (linked : Linked lib i.targets) (slots : i.body.imports = lib.map PublicSpec.layout)
    (cov : Covers i.body c ps)
    (found : fetch i.body c = .ok (a,es)) (allow : Permits ps (auditStep loans c.pc es) qs)
    (exit : exitOK i.body qs a)
    (ready : Ready loans i qs (edges a) ds) (h : actionWP lib ds s K a) : Reaches loans i c ps s K := by
  cases a with
  | fault => exact False.elim h
  | ret xs ts =>
    refine ⟨values s xs, h.2.2, fun k gs => ?_⟩
    have good : xs.length = ts.length ∧ fits (values s xs) 0 ts := ⟨h.1, h.2.1⟩
    have fields := materialize_return (fetch_compatible found) good.1 good.2
    have step : Step (.running i c s k) es (.returning (values s xs) k) :=
      actual found (by simp [advance, fields])
    exact .cons step (.pop (cov.atPoint allow s) exit) (.refl _ _)
  | jump e | marker _ e =>
    exact localStep cov found allow (fun _ => rfl) (direct ready h)
  | assign base types rhs e =>
    rw [actionWP, requireThen, wp_establish, wp_return] at h
    have fields := assign_exact (rhs := rhs) (fetch_compatible found) h.1.1 h.1.2
    exact localStep cov found allow (fun _ => by simp [advance, fields, h.1.1])
      (direct ready (h.2 h.1))
  | guard test e =>
    rw [actionWP, requireThen, wp_establish, wp_return] at h
    exact localStep cov found allow (fun _ => by rw [advance, ite_eq_left h.1])
      (direct ready (h.2 h.1))
  | switch p cases other =>
    obtain ⟨e, choice, after⟩ := selected (cases := cases) (key := p.eval s)
      (other := some other) (ds := ds) (s := s) (K := K) ready h
    exact localStep cov found allow (fun _ => by simp [advance, choice]) after
  | call => exact callStep linked slots cov found allow ready h

/-- No state exploration, case selection or permission transfer is trusted
to the plan generator. Every successor premise is indexed by its real site. -/
theorem ValidPlan.sound {u : Source} {lib : Interface} {site : Site} {rank : Nat} {need : Demand}
    (plan : ValidPlan u lib site rank need) (id : String) (images : List Image)
    (linked : Linked lib images) (slots : u.body.imports = lib.map PublicSpec.layout)
    (s : Store) (K : Store → Prop) (ok : need s K) :
    ∃ r, K r ∧ ∀ k gs, Audited (.running (.link id u.body images) site.control s k)
      (⟨u.loans,site.live⟩ :: gs) (.returning r k) gs := by
  let image := Image.link id u.body images
  have sound : ∀ t Q, need t Q → Reaches u.loans image site.control site.live t Q := by
    refine ValidPlan.rec
      (motive_1 := fun site _ d _ => ∀ t Q, d t Q → Reaches u.loans image site.control site.live t Q)
      (motive_2 := fun f es _ ds _ => Ready u.loans image f es ds) ?_ ?_ ?_ plan
    · intro site row n ds check _ ih t Q h
      have m := inspect_sound check
      exact action_sound (i := image) linked slots m.covers m.fetched m.permitted m.returned ih
        (focus_next h)
    · exact fun _ => .nil
    · intro f e es next k n d ds arrival _ _ ih rest
      obtain ⟨target, perm⟩ := arrive_sound arrival
      refine .cons (fun t Q h => ⟨_, perm, ?_⟩) rest
      rw [target]
      exact ih t Q h
  exact sound s K ok

theorem certify {u : Source} {lib : Interface} {api : PublicSpec} {rank : Nat} {need : Demand}
    (checked : u.validate = .ok ()) (abi : u.body.cfg.layout = api.layout)
    (slots : u.body.imports = lib.map PublicSpec.layout)
    (initial : replay [] (acquire u.body) = .ok (roots u.body))
    (p : ValidPlan u lib (entry u.body) rank need) (h : Discharged api need) :
    CFGCorrect u.body lib api := by
  intro id targets linked
  have native := Source.checkedSlots checked
  refine ⟨abi, ?_, ?_, ?_⟩
  · rw [← abi]
    exact fun r h => native r (by simp [Body.slots, h])
  · rw [← abi]
    exact fun r h => native r (by simp [Body.slots, h])
  intro s pre
  obtain ⟨r, post, trace⟩ := p.sound id targets linked slots s _ (h s pre)
  exact ⟨r, ⟨replay_sound initial, u.loans, Source.checkedSchedule checked, trace⟩, post⟩

run_meta Alaya.Language.audit [``assign_exact, ``ValidPlan.sound, ``certify, ``inspect_sound, ``arrive_sound,
  ``replayEvents_sound, ``Audited.progress, ``Authorized.running, ``Covers.atPoint,
  ``Covers.located, ``absent_forbids, ``Observations.permits, ``Observations.reads, ``Observations.expiry, ``Provides.implements]

end Svr.VC
