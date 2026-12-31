import Svr.VC.Rules
import Svr.Logic.Program.SharedCode

/-! Interference-aware verification conditions for a Rust worker.
Use the same instruction inspection, scalar side conditions and edge
permission replay as sequential code. A caller chooses a shared protocol
and a postcondition that must tolerate interference. -/
namespace Svr.VC.Interference
open Svr.Semantics Svr.Rust Svr.Logic Svr.Spec LifetimeLogic
open Spatial.Shared

abbrev Cut := Site → Values → Prop

def follow (loans : Schedule) (ps : Permissions) (inv : Int → Prop)
    (rest : Cut) (e : Edge) : Condition :=
  fun z _ => match arrive loans ps e with
    | .error _ => False
    | .ok site => 0 ∈ site.control.storage.initialized ∧ inv (z 0) ∧ rest site z

def point (u : Source) (site : Site) (inv : Int → Prop) (post : Values → Prop)
    (rest : Cut) (s : Values) : Prop :=
  match inspect u site with
  | .error _ => False
  | .ok row =>
    let ds := (edges row.action).map (follow u.loans row.after inv rest)
    ∀ v, inv v → actionVC [] u.body.fields.length ds (refresh s v) post row.action

/-- A precomputed row may replace `point` only by a kernel-checked
definitional equality, including every destination and its permissions. -/
def row (size : Nat) (a : Action) (targets : List Site)
    (inv : Int → Prop) (post : Values → Prop) (rest : Cut) (s : Values) : Prop :=
  let ds : List Condition := targets.map fun dst z _ =>
    0 ∈ dst.control.storage.initialized ∧ inv (z 0) ∧ rest dst z
  ∀ v, inv v → actionVC [] size ds (refresh s v) post a

def check (u : Source) (inv : Int → Prop) (post : Values → Prop) (cut : Cut) : Nat → Cut
  | 0 => cut
  | n+1 => fun site => point u site inv post (check u inv post cut n)

theorem stop (u : Source) (inv : Int → Prop) (post : Values → Prop)
    (cut : Cut) (site : Site) (s : Values) :
    check u inv post cut 0 site s = cut site s := rfl

theorem advance (u : Source) (inv : Int → Prop) (post : Values → Prop)
    (cut : Cut) (n : Nat) (site : Site) (s : Values) :
    check u inv post cut (n+1) site s = point u site inv post (check u inv post cut n) s := rfl

variable {x : Cell} {u : Source} {i : Image} {mode : Correctness}
  {post : Values → Prop} {cut : Cut} {site : Site} {s : Values} {n : Nat}
  {loans : Schedule} {ps : Permissions}

/-- A cut ends a finite fragment. At a reachable cut a WP proof has to
supply another nonempty fragment. A TWP proof must bottom out in a
return or supply a separate termination argument. -/
def Reopens (mode : Correctness) (u : Source) (inv : Int → Prop)
    (post : Values → Prop) (cut : Cut) : Prop :=
  ∀ site s, cut site s → mode = .partial ∧ ∃ n, check u inv post cut (n+1) site s

private def family (u : Source) (inv : Int → Prop) (post : Values → Prop) (cut : Cut) : States :=
  fun rank site s => ∃ k, rank = k+2 ∧ check u inv post cut (k+1) site s

private theorem move {a es qs e z} {site : Site}
    (p : TypedStatement u.loans i site.control site.live a es qs)
    (act : Moves i site.control s es a e z)
    (again : Reopens mode u x.inv post cut)
    (after : follow u.loans qs x.inv (check u x.inv post cut n) e z post) :
    Instruction x mode post u.loans i (family u x.inv post cut) (n+2) site s := by
  unfold follow at after
  cases dest : arrive u.loans qs e with
  | error => simp [dest] at after
  | ok dst =>
    rw [dest] at after
    obtain ⟨init,law,rest⟩ := after
    obtain ⟨target,more⟩ := arrive_sound dest
    have step : TypedStep u.loans i site s (es ++ e.events) dst z := by
      simpa only [target] using p.preserve act more
    cases n with
    | zero =>
      obtain ⟨h,k,next⟩ := again dst z rest
      exact .move (m := k+2) step init law (by simp [h]) ⟨_,rfl,next⟩
    | succ k =>
      exact .move (m := k+2) step init law (fun _ => by omega) ⟨_,rfl,rest⟩

private theorem selected {cases : List (Int × Edge)} {other : Edge}
    {key : Int} {f : Edge → Condition}
    (ok : casesVC key (cases.map Prod.fst) ((cases.map Prod.snd ++ [other]).map f) s post) :
    ∃ e, Semantics.select key cases (some other) = some e ∧ f e s post := by
  induction cases with
  | nil => exact ⟨other,rfl,ok⟩
  | cons pair cases ih =>
    obtain ⟨v,e⟩ := pair
    by_cases eq : key = v
    · exact ⟨e,by simp [Semantics.select,eq],ok.1 eq⟩
    · obtain ⟨chosen,yes,next⟩ := ih (ok.2 eq)
      exact ⟨chosen,by simp [Semantics.select,eq,yes],next⟩

private theorem action {a es qs}
    (p : TypedStatement u.loans i site.control site.live a es qs)
    (exit : exitOK i.body qs a)
    (again : Reopens mode u x.inv post cut)
    (ok : actionVC [] i.body.fields.length
      ((edges a).map (follow u.loans qs x.inv (check u x.inv post cut n))) s post a) :
    Instruction x mode post u.loans i (family u x.inv post cut) (n+2) site s := by
  cases a with
  | fault | allocArray | freeArray | copyArray | formIndex | allocate | release | loadIndex | storeIndex =>
    exact False.elim ok
  | ret xs => exact .ret p exit (fun _ => by omega) ok
  | jump => exact move p p.moveJump again ok
  | clear => exact move p p.moveClear again ok
  | rmw => exact move p (p.moveRmw ok.1) again (ok.2 ok.1)
  | assign => exact move p (p.moveAssign ok.1) again (ok.2 ok.1)
  | guard => exact move p (p.moveGuard ok.1) again (ok.2 ok.1)
  | switch test cases other =>
    obtain ⟨e,choice,after⟩ := selected (key := test.eval s) (cases := cases) (other := other)
      (s := s) (post := post) (f := follow u.loans qs x.inv (check u x.inv post cut n)) ok
    exact move p (p.moveSwitch choice) again after
  | call => simp [actionVC] at ok

private theorem closed (same : i.body = u.body) (again : Reopens mode u x.inv post cut) :
    Closed x mode post u.loans i (family u x.inv post cut) := by
  rintro _ loc z ⟨k,rfl,ok⟩ v law
  rw [check,point] at ok
  cases row : inspect u loc with
  | error => simp [row] at ok
  | ok info =>
    rw [row] at ok
    have inspected := inspect_sound row
    exact action (inspected.instruction i same) (by rw [same]; exact inspected.returned)
      again (by rw [same]; exact ok v law)

def start (u : Source) (inv : Int → Prop) (post : Values → Prop)
    (cut : Cut) (s : Values) (length : Nat) : Prop :=
  ∀ v, inv v → check u inv post cut length (entry u.body)
    (gather (refresh s v) u.body.cfg.signature.order)

/-- The worker theorem binds the interference-aware VCs to the exact
compiled image, validated borrow schedule and initial permission trace. -/
theorem worker (same : i.body = u.body) (checked : u.validate = .ok ())
    (initial : replay [] (acquire u.body) = .ok (roots u.body))
    (args : Arguments x i.body.cfg.signature s)
    (again : Reopens mode u x.inv post cut)
    (ok : start u x.inv post cut s (n+1)) : Worker x mode post i s (n+2) := by
  refine ⟨by rw [same]; exact Source.checkedLayout checked,args,
    u.loans,family u x.inv post cut,?_,?_,closed same again,?_⟩
  · rw [same]; exact Source.checkedSchedule checked
  · rw [same]; exact replay_sound initial
  · intro v law
    rw [same]
    exact ⟨n,rfl,ok v law⟩

def noCuts : Cut := fun _ _ => False

theorem straight (same : i.body = u.body) (checked : u.validate = .ok ())
    (initial : replay [] (acquire u.body) = .ok (roots u.body))
    (args : Arguments x i.body.cfg.signature s)
    (ok : start u x.inv post noCuts s (n+1)) : Worker x mode post i s (n+2) :=
  worker same checked initial args (fun _ _ absent => absent.elim) ok

/-- Each fragment takes at least one actual step. The planner suggests
the extra instruction count and the exact sites at which a WP proof
can restart. An invalid hint leaves an unprovable goal. -/
structure Fragments where
  entryExtra : Nat
  loops : List (Site × Nat)
  deriving Lean.ToExpr

def boundary (plan : Fragments) (invariant : Cut) : Cut :=
  fun site s => site ∈ plan.loops.map Prod.fst ∧ invariant site s

def preserve (u : Source) (inv : Int → Prop) (post : Values → Prop)
    (plan : Fragments) (invariant : Cut) : Prop :=
  ∀ loop ∈ plan.loops, ∀ z, invariant loop.1 z →
    check u inv post (boundary plan invariant) (loop.2+1) loop.1 z

theorem service {plan : Fragments} {invariant : Cut}
    (same : i.body = u.body) (checked : u.validate = .ok ())
    (initial : replay [] (acquire u.body) = .ok (roots u.body))
    (args : Arguments x i.body.cfg.signature s)
    (again : preserve u x.inv post plan invariant)
    (ok : start u x.inv post (boundary plan invariant) s (plan.entryExtra+1)) :
    Worker x .partial post i s (plan.entryExtra+2) := by
  refine worker same checked initial args ?_ ok
  rintro site z ⟨mem,hold⟩
  obtain ⟨loop,member,rfl⟩ := List.mem_map.mp mem
  exact ⟨rfl,loop.2,again loop member z hold⟩

end Svr.VC.Interference
