import Alaya.Language.Planning.Build
import Alaya.Evidence.Quotation

/-! Independent elaboration at an author-specified obligation. All
positions in a proof term see the current permission-filtered context.
Only an explicit hole gives rise to a search request. -/
namespace Alaya.Language.Refine
open Alaya Alaya.Proof Alaya.Evidence

structure View where
  depth : Nat
  ctx : LocalContext
  names : List String
  deriving Repr

def View.push (v : View) (b : Binder) : View :=
  let ctx := v.ctx.extend b.parameter.extension
  match b.parameter with
  | .arbitrary .. => ⟨v.depth + 1, ctx, v.names⟩
  | .assume .. => ⟨v.depth, ctx, b.name :: v.names⟩

abbrev Views := List (Option String × View)

def find (vs : Views) (name : Option String) : Except String View := do
  let some (_,v) := vs.find? (·.1 == name) | throw s!"scope: unknown proof context {name}"
  return v

/-- The local names include only hypotheses actually visible at this
obligation. An index in the resulting expression counts assumptions,
independently of the number of value binders. -/
def read (slots : List Raw) (v : View) (head : Head) : Except String Head := do
  let term := fill slots v.depth
  match head with
  | .localFact name =>
    if name.isEmpty || (v.names.filter (· == name)).length != 1 then
      throw s!"scope: unavailable or ambiguous evidence {name}"
    return .premise (v.names.idxOf name)
  | .specialize xs => return .specialize (← xs.mapM term)
  | .witness p x => return .witness (← term p) (← term x)
  | .eliminate r => return .eliminate (← term r)
  | .refl x => return .refl (← term x)
  | .rewrite dir path x y => return .rewrite dir path (← term x) (← term y)
  | .change p n => return .change (← term p) n
  | .unfold id p => return .unfold id (← term p)
  | .hole (some p) => return .hole (some (← term p))
  | other => return other

def prepare (job : Obligation) (author : Authored) : Except String (Views × Expression) := do
  let e := author.expression
  let _ ← e.header
  let mut views : Views := [(none, ⟨0, job.claim.context, job.facts⟩)]
  let mut binders := []
  for b in e.binders do
    let parent ← find views b.within
    let param ← match b.parameter with
      | .arbitrary a => pure (Parameter.arbitrary a)
      | .assume p => do pure (Parameter.assume (← fill author.values parent.depth p))
    let b := {b with parameter := param}
    views := (some b.name, parent.push b) :: views
    binders := b :: binders
  let mut lets := []
  let mut bound : List String := []
  for b in e.lets do
    let v ← find views b.within
    unless b.args.all (bound.contains ·) do throw s!"scope: forward or missing reference in {b.name}"
    let head ← read author.values v b.head
    if let .rule id _ := head then
      unless job.claim.allowed.contains id do throw s!"permission: rule {id} is not allowed"
    if let .hole _ := head then
      unless b.args.isEmpty do throw "evidence: a hole cannot have subproofs"
    else
      let _ ← head.apply (b.args.map fun _ => 0)
    bound := b.name :: bound
    lets := {b with head} :: lets
  unless bound.contains e.result do throw s!"scope: no such result {e.result}"
  return (views, {e with binders := binders.reverse, lets := lets.reverse})

/-- None of the following local type propagation is evidence. It only
determines what to ask at an underscore. Explicit hole types always
remain fixed. The assembled term is checked by Alaya in its entirety. -/
abbrev Known := List (String × Raw)

def known (table : Known) (id : String) := (table.find? (·.1 == id)).map Prod.snd

def typeOf (env : Proof.Environment) (q : Claim) (v : View) (t : Raw) : Option RawTy := do
  let .ok r := env.registry q | none
  let .ok vars := v.ctx.vars.mapM (RawTy.checkUsing r.resolver.types q.params) | none
  let .ok value := r.resolver.check _ vars t | none
  return value.ty.erase

def infer (env : Proof.Environment) (q : Claim) (e : Expression) (v : View)
    (table : Known) (b : Binding) : Option Raw := do
  let arg : Nat → Option Raw := fun i => b.args[i]?.bind (known table)
  match b.head with
  | .premise i => v.ctx.hypotheses[i]?
  | .rule id ts =>
    let r ← (lookupRule env id).toOption
    (r.statement.instantiateTypes ts).toOption
  | .specialize xs => (specialize (← arg 0) xs).toOption
  | .introduce | .funext =>
    let first ← b.args.head?
    let frame ← (← e.lets.find? (·.name == first)).within
    let c ← e.binders.find? (·.name == frame)
    let body ← arg 0
    match b.head, c.parameter with
    | .introduce, .arbitrary a => return all a body
    | .introduce, .assume p => return binary "Imp" p body
    | .funext, .arbitrary a =>
      let (t,x,y) ← (equation body).toOption
      return equality (.arr a t) (.lam a x) (.lam a y)
    | _, _ => none
  | .lift =>
    let scope ← b.within
    let binder ← e.binders.find? (·.name == scope)
    match binder.parameter with
    | .arbitrary .. => return shift 1 0 (← arg 0)
    | .assume .. => arg 0
  | .modusPonens => return (← (binaryArgs "Imp" (← arg 0)).toOption).2
  | .both => return binary "And" (← arg 0) (← arg 1)
  | .left => return (← (binaryArgs "And" (← arg 0)).toOption).1
  | .right => return (← (binaryArgs "And" (← arg 0)).toOption).2
  | .witness p _ | .change p _ | .hole (some p) | .unfold _ p | .eliminate p => return p
  | .refl x => return equality (← typeOf env q v x) x x
  | .symm =>
    let (t,x,y) ← (equation (← arg 0)).toOption
    return equality t y x
  | .trans =>
    let (t,x,_) ← (equation (← arg 0)).toOption
    let (_,_,z) ← (equation (← arg 1)).toOption
    return equality t x z
  | .congr =>
    let (.arr _ cod,f,g) ← (equation (← arg 0)).toOption | none
    let (_,x,y) ← (equation (← arg 1)).toOption
    return equality cod (.app f x) (.app g y)
  | .rewrite _ _ x y => return equality (← typeOf env q v x) x y
  | .transport => return (← (equation (← arg 0)).toOption).2.1
  | .normalize _ | .localFact _ | .hole none => none

end Alaya.Language.Refine
