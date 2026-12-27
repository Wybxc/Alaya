import Alaya.Language.Planning.Invoke

namespace Alaya.Language
open Alaya Alaya.Proof

abbrev Arms := List (String × Nat × String × Code)
abbrev Continue := Focus → Code → Build StepId

namespace Focus

def variables (f : Focus) (k : Focus → Build StepId) : Nat → Build StepId
  | 0 => k f
  | n+1 => do
    let (ty, body) ← liftResult <| binder "Forall" f.goal
    f.introduce (.variableOf ty) none fun g => variables {g with goal := body} k n

def assumptions (f : Focus) (k : Focus → Build StepId) : List String → Build StepId
  | [] => k f
  | name :: names => do
    let (h, q) ← liftResult <| binaryArgs "Imp" f.goal
    f.introduce (.assumption h) (some name) fun g => assumptions {g with goal := q} k names

private def bringBack (f : Focus) (h : StepId) (order : List Raw) : Nat → Build StepId
  | 0 => do
    let atArgs ← f.applyProof h order
    f.emit (.convert f.goal atArgs 4096)
  | n+1 => do
    let (ty, body) ← liftResult <| binder "Forall" f.goal
    f.introduce (.variableOf ty) none fun g => do
      let raised ← g.emit (.weaken h)
      bringBack {g with goal := body} raised order n

def slotsFor (f : Focus) (n : Nat) : Focus :=
  {f with slots := (arguments n).reverse ++ f.slots}

private def hypotheses (f : Focus) (motive : Raw) (d : Option Law)
    (k : Focus → Build StepId) : List Raw → Build StepId
  | [] => k f
  | field :: fields => do
    let (prop, q) ← liftResult <| binaryArgs "Imp" f.goal
    unless prop == (← f.normal (.app motive field)) do
      throw s!"eliminator: recursive premise does not describe field in {f.path}"
    f.introduce (.assumption prop) none fun g => do
      let recs := match d with
        | some law => ⟨law, field, 0⟩ :: g.smaller
        | none => g.smaller
      hypotheses {g with smaller := recs, goal := q} motive d k fields

/-- Check a pattern against the *actual* instantiated theorem. A misspelled
constructor, wrong field list or substituted IH cannot change the goal. -/
private def arm (f : Focus) (ctor : Constructor) (types : List RawTy) (motive : Raw)
    (d : Option Law) (name : String) (body : Code) (k : Continue) : Build StepId := do
  variables f (fun context => do
    let xs := arguments ctor.fields
    let value := xs.foldl Raw.app (.const ctor.id types)
    let lifted := shift ctor.fields 0 motive
    let fields ← ctor.recursive.mapM fun i => do
      let some arg := xs[i]? | throw "eliminator: invalid recursive position"
      pure arg
    hypotheses context lifted d (fun g => do
      unless (← g.normal (.app lifted value)) == g.goal do
        throw s!"eliminator: constructor result mismatch in {g.path}"
      match d with
      | none =>
        let g := g.slotsFor ctor.fields
        g.assumptions (fun t => k t body) [name]
      | some law =>
        unless name.isEmpty do throw "scope: induction does not introduce a branch equation"
        let some i := law.decreases | throw "eliminator: missing decrease index"
        let n := law.args.length - 1
        g.variables (fun t => do
          let other := arguments n
          let args := other.take i ++ [shift n 0 value] ++ other.drop i
          let slots := (xs.reverse.map (shift n 0)) ++ args.reverse ++ t.slots
          assumptions {t with slots} (fun u => k u body) (law.requires.map Prod.fst)) n) fields)
    ctor.fields

private def byFamily (f : Focus) (ty : RawTy) (motive : Raw) (d : Option Law)
    (arms : Arms) (k : Continue) : Build StepId := do
  let .ctor name types := ty | throw "match: need a registered data type"
  let [family] := f.input.basis.families.filter (·.id == name)
    | throw s!"match: unknown or ambiguous data type {name}"
  let (p, h) ← f.useRule ⟨family.principle, types.list, [motive]⟩
  let mut rest ← f.normal p
  let mut root ← f.emit (.beta h 4096)
  unless arms.length == family.cases.length do throw s!"coverage: expected all cases of {name}"
  for ctor in family.cases do
    let [(_, n, name, body)] := arms.filter (·.1 == ctor.label)
      | throw s!"coverage: expected exactly one {ctor.label} arm"
    unless n == ctor.fields do throw s!"pattern: wrong arity for {ctor.label}"
    let (caseGoal, tail) ← liftResult <| binaryArgs "Imp" rest
    let g := {f.atPath ctor.label with goal := caseGoal}
    let sub ← g.arm ctor types.list motive d name body k
    root ← f.emit (.apply root sub)
    rest := tail
  let expected ← f.normal (all ty (.app (shift 1 0 motive) (.var 0)))
  unless rest == expected do throw s!"eliminator: conclusion of {family.principle}"
  return root

/-- Ordinary case analysis adds the equation relating the actual scrutinee
to each constructor. Even if the only registered rule is induction, the
extra inductive premises are hidden from the branch. -/
def byValue (f : Focus) (subject : Raw) (arms : Arms) (k : Continue) : Build StepId := do
  let value ← f.read subject
  let ty ← f.typeOf value
  let eq := equality ty (shift 1 0 value) (.var 0)
  let motive := Raw.lam ty (binary "Imp" eq (shift 1 0 f.goal))
  let h ← f.byFamily ty motive none arms k
  let h ← f.emit (.specialize h [value])
  let eqProof ← f.emit (.refl value)
  let statement := binary "Imp" (equality ty value value) f.goal
  let h ← f.emit (.convert statement h 4096)
  f.emit (.apply h eqProof)

/-- Move the decreasing parameter to the front of the motive, quantifying
all other parameters. Restore the declared order only after induction. -/
def induction (f : Focus) (d : Law) (subject : Raw) (arms : Arms)
    (k : Continue) : Build StepId := do
  let some key := d.decreases | throw "decreases: missing parameter"
  let some (_, ty) := d.args[key]? | throw "decreases: out of range"
  let n := d.args.length
  unless subject == .var (n - 1 - key) do throw "decreases: must match the declared parameter"
  let perm := key :: removeAt (List.range n) key
  let vars := (List.range n).reverse.map fun i => Raw.var (n - 1 - perm.idxOf i)
  let slots := vars ++ f.slots.map (shift n 0)
  let post := d.requires.foldr (fun h p => binary "Imp" h.2 p) d.goal
  let post ← liftResult <| fill slots 0 post
  let motive := Raw.lam ty ((removeAt d.args key).foldr (fun a p => all a.2 p) post)
  let h ← f.byFamily ty motive (some d) arms k
  let order := perm.map fun i => Raw.var (n - 1 - i)
  f.bringBack h order n

/-- A general cover consumes premises and branches and must reconstruct the
original goal. The classical conditional is one registered instance. -/
def byCover (f : Focus) (site : Site) (inv : Invocation) (premises : Nat) (hint : Hint) (arms : Arms)
    (k : Continue) : Build StepId := do
  let [cover] := f.input.basis.covers.filter (·.id == inv.id)
    | throw s!"coverage: unregistered principle {inv.id}"
  unless cover.premises == premises && cover.cases.length == arms.length do
    throw s!"coverage: wrong premise or arm count for {inv.id}"
  if inv.id != "proof.if" then f.accessible inv.id
  let args ← inv.arguments.mapM f.read
  let (p, h) ← f.useRule {inv with arguments := args ++ [f.goal]}
  let (p, h) ← f.discharge site hint ⟨p, h, premises, false⟩
  let mut rest := p
  let mut root := h
  if arms.isEmpty then throw "coverage: empty eliminator"
  for (label, n) in cover.cases do
    let [(_, arity, name, body)] := arms.filter (·.1 == label)
      | throw s!"coverage: expected exactly one {label} arm"
    unless n == arity do throw s!"coverage: invalid field count for {label}"
    let (branch, tail) ← liftResult <| binaryArgs "Imp" rest
    let g := {f.atPath label with goal := branch}
    let sub ← g.variables (fun t => (t.slotsFor n).assumptions (fun u => k u body) [name]) n
    root ← f.emit (.apply root sub)
    rest := tail
  unless rest == f.goal do throw s!"coverage: incomplete or wrong conclusion for {inv.id}"
  return root

end Focus
end Alaya.Language
