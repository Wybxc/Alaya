import Svr.VC.Inspect
import Svr.Link.Provides

/-! Pure side conditions for the spatial instruction rules. Each row
is certified directly as a sufficient premise of the Noel WP, with
the actual source point, rank and permission graph as indices. -/
namespace Svr.VC
open Svr.Rust Svr.Semantics Svr.Logic Svr.Spec Svr.Link LifetimeLogic

abbrev Condition := Values → (Values → Prop) → Prop

def first : List Condition → Condition
  | [] => fun _ _ => False
  | k :: _ => k

def casesWP (key : Int) : List Int → List Condition → Condition
  | [], ds => first ds
  | _ :: _, [] => fun _ _ => False
  | v :: vs, d :: ds => fun s K =>
    (key = v → d s K) ∧ (key ≠ v → casesWP key vs ds s K)

def resumeWP (size width : Nat) (d : Delivery) (ds : List Condition)
    (s : Values) (K : Values → Prop) (out : Values) :=
  let after := resumed size s d width out
  match d.resume with
  | .direct _ => first ds after K
  | .select choices => casesWP (out 0) (choices.map Prod.fst) ds after K

def requireThen (p : Prop) (s : Values) (ds : List Condition) (K : Values → Prop) :=
  p ∧ (p → first ds s K)

def actionWP (lib : Interface) (size : Nat) (ds : List Condition) (s : Values)
    (K : Values → Prop) : Action → Prop
  | .ret xs => K (values s xs)
  | .fault => False
  | .jump _ | .clear .. => first ds s K
  | .assign base ts rhs _ =>
    let r := values s (exactFields rhs)
    requireThen (fits r 0 ts) (patch size s (List.range' base ts.length) r.data) ds K
  | .guard test _ => requireThen (test.eval s = 1) s ds K
  | .switch test cases _ => casesWP (test.eval s) (cases.map Prod.fst) ds s K
  | .call slot args delivery =>
    match lib[slot]? with
    | none => False
    | some api => api.contract.call (values s args)
        (resumeWP size api.signature.resultWidth delivery ds s K)

def condition (lib : Interface) (size : Nat) (pc : Point) (i : Inspection)
    (ds : List Condition) : Condition :=
  fun s K => focus pc s (actionWP lib size ds s K i.action) i.steps

/-- Clients are parametric in the linked implementations. Each proof
is an entailment into the Rust WP, independent of the plan generator. -/
def Proves (u : Source) (lib : Interface) (site : Site) (rank : Nat) (need : Condition) : Prop :=
  ∀ id targets, Linked lib targets → u.body.imports = lib.map PublicSpec.signature →
    ∀ s K, need s K → WP u.loans (.link id u.body targets) site.control site.live rank s K

inductive Alternatives (loans : Schedule) (i : Image) (ps : Permissions) (n : Nat) :
    List Edge → List Condition → Prop where
  | nil : Alternatives loans i ps n [] []
  | cons {e es d ds} :
      (∀ s K, d s K → Follows loans i ps n e s K) →
      Alternatives loans i ps n es ds → Alternatives loans i ps n (e :: es) (d :: ds)

theorem Alternatives.weaken {loans i ps n es ds m}
    (p : Alternatives loans i ps n es ds) (le : n ≤ m) : Alternatives loans i ps m es ds := by
  induction p with
  | nil => exact .nil
  | cons h _ ih => exact .cons (fun s K next => (h s K next).weaken le) ih

def Successors (u : Source) (lib : Interface) (ps : Permissions) (es : List Edge)
    (n : Nat) (ds : List Condition) : Prop :=
  ∀ id targets, Linked lib targets → u.body.imports = lib.map PublicSpec.signature →
    Alternatives u.loans (.link id u.body targets) ps n es ds

theorem Successors.nil (u : Source) (lib : Interface) (f : Permissions) :
    Successors u lib f [] 0 [] := fun _ _ _ _ => .nil

theorem Successors.cons (u : Source) (lib : Interface) {f e es next k n d ds}
    (arrival : arrive u.loans f e = .ok next) (proof : Proves u lib next k d)
    (rest : Successors u lib f es n ds) : Successors u lib f (e :: es) (max k n) (d :: ds) := by
  intro id targets linked slots
  obtain ⟨target,perm⟩ := arrive_sound arrival
  refine .cons ?_ ((rest id targets linked slots).weaken (Nat.le_max_right ..))
  intro s K ok
  refine ⟨_,perm,?_⟩
  rw [target]
  exact (proof id targets linked slots s K ok).weaken (Nat.le_max_left ..)

def Discharged (api : PublicSpec) (need : Condition) : Prop :=
  ∀ s, api.contract.pre s → need (gather s api.signature.order) (api.contract.post s)

end Svr.VC
