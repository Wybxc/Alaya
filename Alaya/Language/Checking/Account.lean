import Alaya.Language.Checking.Intent

namespace Alaya.Language
open Alaya Alaya.Proof Lean

def rootClaim (r : Intent.Registry) (p : Program) (permissions : List String) : Claim where
  name := p.law.id
  params := p.law.params
  allowed := permissions
  definitions := r.definitions
  context := r.ambient
  target := p.law.statement

/-- A certificate of correspondence to the *program*. Jobs here are in
source order. Both the obligation interpreter and the projection of the
checked judgments are reduced by the kernel. -/
def Accounted {s : TypeSig} {m : TypeInterp s} (lib : Library m)
    (r : Intent.Registry) (p : Program) (root : Claim) (jobs : List Obligation) : Prop :=
  root = rootClaim r p root.allowed ∧
  Intent.schedule r p = .ok (jobs.map Intent.Requirement.ofJob) ∧
  Covered lib (root :: jobs.map Obligation.claim)

namespace Accounted
variable {s : TypeSig} {m : TypeInterp s} {lib : Library m}
  {r : Intent.Registry} {p : Program} {root : Claim} {jobs : List Obligation}

theorem conclusion (h : Accounted lib r p root jobs) :
    root.target = p.law.statement ∧ Claim.holds lib root := ⟨congrArg Claim.target h.1, h.2.2.1⟩

-- Project a source job from an installed schedule without re-running
-- the planner or evaluating the whole program for each lookup.
theorem position {k : Nat} {job : Obligation}
    (proof : Accounted lib r p root jobs) (row : jobs[k]? = some job) :
    ((Intent.schedule r p).toOption.bind fun items => items[k]?) =
       some (Intent.Requirement.ofJob job) := by
  rw [proof.2.1]
  change (jobs.map Intent.Requirement.ofJob)[k]? = _
  rw [List.getElem?_map, row]
  rfl

theorem all_required (h : Accounted lib r p root jobs) {required : List Intent.Requirement}
    (steps : Intent.schedule r p = .ok required) (e : Intent.Requirement) (here : e ∈ required) :
    ∃ job ∈ jobs, Intent.Requirement.ofJob job = e ∧ Claim.holds lib job.claim := by
  rw [h.2.1] at steps
  cases steps
  obtain ⟨job, hin, eq⟩ := List.mem_map.mp here
  exact ⟨job, hin, eq, (covered_iff _ _).mp h.2.2 _ (List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨job, hin, rfl⟩))⟩

/-- Every source sequent, including the full typed local context, is
true in the linked interpretation. This eliminates the intermediate
jobs from the statement used by clients. -/
theorem obligations (h : Accounted lib r p root jobs) :
    ∃ required, Intent.schedule r p = .ok required ∧
      ∀ e ∈ required, Claim.holds lib e.claim := by
  refine ⟨_, h.2.1, ?_⟩
  intro e mem
  obtain ⟨job, _, rfl, proof⟩ := h.all_required h.2.1 e mem
  exact proof

end Accounted

/-- Kernel-only check, separate from the early diagnostics of Intent.align.
Return the checked environment so the caller can install the correspondence
without evaluating the entire schedule a second time. -/
def accountability (lib : Name) (r : Intent.Registry) (p : Program) (root : Claim)
    (ordered : List (Nat × Obligation)) (out : Name) (direct := false) :
    MetaM (Except String Lean.Environment) := do
  let jobs := ordered.map Prod.snd
  let type ← Meta.mkAppM ``Accounted
    #[mkConst lib, toExpr r, toExpr p, toExpr root, toExpr jobs]
  let mut checked := mkConst ``True.intro
  let deps := out :: ordered.map fun (i, _) =>
    if direct then out else out ++ Name.mkSimple s!"requirement{i}"
  for n in deps.reverse do
    checked ← Meta.mkAppM ``And.intro #[mkConst (n ++ `judgment), checked]
  let lhs := mkApp2 (mkConst ``Intent.schedule) (toExpr r) (toExpr p)
  let table ← Meta.mkAppM ``And.intro #[← Meta.mkEqRefl lhs, checked]
  let value ← Meta.mkAppM ``And.intro #[← Meta.mkEqRefl (toExpr root), table]
  let d := Declaration.thmDecl {name := out ++ `accounted, levelParams := [], type, value}
  match checkedExtension (← getEnv) (← getOptions) d with
  | .ok result => return .ok result
  | .error e =>
    let reason := match e with
      | .declTypeMismatch .. => "mismatched obligation"
      | .unknownConstant _ n => s!"unknown constant {n}"
      | .deterministicTimeout => "heartbeat budget"
      | .deepRecursion => "recursion budget"
      | .other s => s
      | .appTypeMismatch .. => "application type mismatch"
      | _ => "bad declaration"
    return .error s!"intent: kernel rejected obligation correspondence ({reason})"

def certifySource (i : Input) (p : Program) (t : Plan)
    (jobs : List (Nat × Obligation)) (out : Name) : MetaM Unit := do
  let r := Intent.registry i p
  match ← accountability i.basis.env.baseName r p t.claim jobs out t.isDirect with
  | .error e => throwError "{p.law.id} / {e}"
  | .ok checked =>
    setEnv checked
    Alaya.Language.audit [out ++ `accounted]

def checkSource (i : Input) (p : Program) (t : Plan) (out : Name) : MetaM Unit := do
  match Intent.align (Intent.registry i p) p t.jobs with
  | .ok jobs => certifySource i p t jobs out
  | .error e => throwError "{e}"

run_meta Alaya.Language.audit [``Accounted.conclusion, ``Accounted.all_required, ``Accounted.obligations]

end Alaya.Language
