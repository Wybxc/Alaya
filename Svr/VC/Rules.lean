import Svr.VC.Inspect
import Svr.Link.Provides
import Svr.Logic.Symbolic.WP
import Svr.Logic.Primitive

/-! A row is a predicate transformer with references to its immediate
successors. These propositions have no interpreter. A call universally
quantifies over the public contract, including its final owner cells. -/
namespace Svr.VC
open Svr.Rust Svr.Semantics Svr.Logic Svr.Spec

abbrev Demand := Store → (Store → Prop) → Prop

def first : List Demand → Demand
  | [] => fun _ _ => False
  | k :: _ => k

def casesWP (key : Int) : List Int → List Demand → Demand
  | [], ds => first ds
  | _ :: _, [] => fun _ _ => False
  | v :: vs, d :: ds => fun s K =>
    (key = v → d s K) ∧ (key ≠ v → casesWP key vs ds s K)

def resumeWP (d : Delivery) (ds : List Demand) (s : Store) (K : Store → Prop) (out : Store) :=
  let after := publish out s d.writes
  match d.resume with
  | .direct _ => first ds after K
  | .select choices => casesWP (out 0) (choices.map Prod.fst) ds after K

def requireThen (p : Prop) (s : Store) (ds : List Demand) (K : Store → Prop) :=
  wp (establish p (ret s)) (fun t => first ds t K)

def actionWP (lib : Interface) (ds : List Demand) (s : Store) (K : Store → Prop) : Action → Prop
  | .ret xs ts =>
    let r := values s xs
    xs.length = ts.length ∧ fits r 0 ts ∧ K r
  | .fault => False
  | .jump _ | .marker .. => first ds s K
  | .assign base ts rhs _ =>
    let xs := exactFields rhs
    let t := update s base xs.length (values s xs)
    requireThen (ts.length = xs.length ∧ fits t base ts) t ds K
  | .guard test _ => requireThen (test.eval s = 1) s ds K
  | .switch test cases _ => casesWP (test.eval s) (cases.map Prod.fst) ds s K
  | .call slot args delivery =>
    match lib[slot]? with
    | none => False
    | some api => api.contract.call (values s args) (resumeWP delivery ds s K)

def demand (lib : Interface) (pc : Point) (i : Inspection) (ds : List Demand) : Demand :=
  fun s K => focus pc s (actionWP lib ds s K i.action) i.steps

/- Only a certificate for a strictly earlier row can discharge an edge.
The rank is one plus the maximum successor rank. Both lists are fixed by
the source fetch, including every switch arm and every returned view. -/
mutual
  inductive ValidPlan (u : Source) (lib : Interface) : Site → Nat → Demand → Prop where
    | row (site : Site) (i : Inspection) (n : Nat) (ds : List Demand) :
        inspect u site = .ok i →
        Successors u lib i.after (edges i.action) n ds →
        ValidPlan u lib site (n+1) (demand lib site.control.pc i ds)
  inductive Successors (u : Source) (lib : Interface) : LifetimeLogic.Permissions → List Edge → Nat → List Demand → Prop where
    | nil (f : LifetimeLogic.Permissions) : Successors u lib f [] 0 []
    | cons {f e es next k n d ds} :
        arrive u.loans f e = .ok next →
        ValidPlan u lib next k d →
        Successors u lib f es n ds →
        Successors u lib f (e :: es) (max k n) (d :: ds)
end

def Discharged (api : PublicSpec) (need : Demand) : Prop :=
  ∀ s, api.contract.pre s → need s (api.contract.post s)

end Svr.VC
