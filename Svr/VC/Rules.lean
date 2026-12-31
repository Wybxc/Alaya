import Svr.VC.Inspect
import Svr.Link.Calls

/-! Pure side conditions for the spatial instruction rules. Each row
is certified directly as a sufficient premise of the statement rule, with
the actual source point and permission graph as indices. -/
namespace Svr.VC
open Svr.Rust Svr.Semantics Svr.Logic Svr.Spec Svr.Link LifetimeLogic

abbrev Condition := Values → (Values → Prop) → Prop

def first : List Condition → Condition
  | [] => fun _ _ => False
  | k :: _ => k

def casesVC (key : Int) : List Int → List Condition → Condition
  | [], ds => first ds
  | _ :: _, [] => fun _ _ => False
  | v :: vs, d :: ds => fun s K =>
    (key = v → d s K) ∧ (key ≠ v → casesVC key vs ds s K)

def resumeVC (size width : Nat) (d : Delivery) (ds : List Condition)
    (s : Values) (K : Values → Prop) (out : Values) :=
  let after := resumed size s d width out
  match d.resume with
  | .direct _ => first ds after K
  | .pointer _ choices => casesVC (out 0) (choices.map Prod.fst) ds after K

def requireThen (p : Prop) (s : Values) (ds : List Condition) (K : Values → Prop) :=
  p ∧ (p → first ds s K)

def actionVC (lib : Interface) (size : Nat) (ds : List Condition) (s : Values)
    (K : Values → Prop) (action : Action) (mode : Correctness := .total) : Prop :=
  match action with
  | .ret xs => K (values s xs)
  -- Scalar facts alone cannot supply an indexed ownership assertion.
  | .fault | .allocArray .. | .freeArray .. | .copyArray .. | .formIndex .. | .allocate .. | .release .. | .loadIndex .. | .storeIndex .. => False
  | .jump _ | .clear .. => first ds s K
  | .rmw op base ty arg dest _ =>
    requireThen (rmwSafe ty (s base) (arg.eval s)) (rmwState size s op base ty arg dest) ds K
  | .assign base ts rhs _ =>
    let r := values s (exactFields rhs)
    requireThen (fits r 0 ts) (patch size s (List.range' base ts.length) r.data) ds K
  | .guard test _ => requireThen (test.eval s = 1) s ds K
  | .switch test cases _ => casesVC (test.eval s) (cases.map Prod.fst) ds s K
  | .call slot args delivery =>
    match lib[slot]? with
    | none => False
    | some api =>
      if delivery.bases = [] then
        api.mode.covers mode ∧ api.contract.call (values s args)
          (resumeVC size api.signature.resultWidth delivery ds s K)
      else False

def condition (mode : Correctness) (lib : Interface) (size : Nat) (pc : Point) (i : Inspection)
    (ds : List Condition) : Condition :=
  fun s K => focus pc s (actionVC lib size ds s K i.action mode) i.marks.steps

open Spatial (Scope)

/-- The bound is contravariant. A checked row may be used with any
smaller collection of observations, in the same public mode. -/
def Proves (u : Source) (lib : Interface) (mode : Correctness) (bound : Scope)
    (site : Site) (need : Condition) : Prop :=
  ∀ scope : Scope, scope ≤ bound → scope ≤ .full mode →
    ∀ i : Image, i.body = u.body → ∀ calls : Calls i lib, u.body.imports = lib.map PublicSpec.signature →
      ∀ s K, need s K → StmtWP u.loans i site.control site.live s K calls.reserve privateFrame scope

theorem Proves.restrict {u lib mode bound site need} (p : Proves u lib mode bound site need)
    {smaller : Scope} (sub : smaller ≤ bound) : Proves u lib mode smaller site need :=
  fun scope h => p scope (Scope.trans h sub)

inductive Alternatives (reserve : Nat) (scope : Scope) (loans : Schedule) (i : Image) (ps : Permissions) :
    List Edge → List Condition → Prop where
  | nil : Alternatives reserve scope loans i ps [] []
  | cons {e es d ds} :
      (∀ s K, d s K → Follows loans i ps e s K reserve scope) →
      Alternatives reserve scope loans i ps es ds → Alternatives reserve scope loans i ps (e :: es) (d :: ds)

def Successors (u : Source) (lib : Interface) (mode : Correctness) (bound : Scope)
    (ps : Permissions) (es : List Edge) (ds : List Condition) : Prop :=
  ∀ scope : Scope, scope ≤ bound → scope ≤ .full mode →
    ∀ i : Image, i.body = u.body → ∀ calls : Calls i lib, u.body.imports = lib.map PublicSpec.signature →
      Alternatives calls.reserve scope u.loans i ps es ds

theorem Successors.nil (u : Source) (lib : Interface) (mode : Correctness) (bound : Scope)
    (f : Permissions) : Successors u lib mode bound f [] [] := fun _ _ _ _ _ _ _ => .nil

theorem Successors.cons (u : Source) (lib : Interface) (mode : Correctness) (bound : Scope)
    {f e es next d ds} (arrival : arrive u.loans f e = .ok next)
    (proof : Proves u lib mode bound.prior next d)
    (rest : Successors u lib mode bound f es ds) :
    Successors u lib mode bound f (e :: es) (d :: ds) := by
  intro scope sub le i body linked slots
  obtain ⟨target,perm⟩ := arrive_sound arrival
  refine .cons ?_ (rest scope sub le i body linked slots)
  intro s K ok
  refine ⟨_,perm,?_⟩
  rw [target]
  exact proof _ (Scope.restrict sub) (Scope.trans scope.earlier le) i body linked slots s K ok

def Discharged (api : PublicSpec) (need : Condition) : Prop :=
  ∀ s, api.contract.pre s → need (gather s api.signature.order) (api.contract.post s)

end Svr.VC
