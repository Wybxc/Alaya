import Alaya.BI.Logic
import Lean.Meta

/-! Selecting an occurrence in a separating conjunction produces evidence
for a split and the exact remaining frame. This is BI-specific: exchange
and reassociation are justified here, never by the host's variable model. -/
namespace Alaya.BI

section
variable {A : Type} (b : Noel.BI A) (p q x r : A)

theorem selectLeft (h : entails b p (sep b x r)) :
    entails b (sep b p q) (sep b x (sep b r q)) :=
  trans b _ _ _ (mono b _ _ _ _ h (refl b q)) (assoc b x r q)

theorem selectRight (h : entails b q (sep b x r)) :
    entails b (sep b p q) (sep b x (sep b p r)) :=
  trans b _ _ _ (mono b _ _ _ _ (refl b p) h) (exchange b p x r)

theorem selectPair (frame : A) (first : entails b p (sep b x r))
    (next : entails b r (sep b q frame)) :
    entails b p (sep b (sep b x q) frame) :=
  trans b _ _ _ first (trans b _ _ _ (mono b _ _ _ _ (refl b _) next) (unassoc b _ _ _))

theorem whole (a : A) : entails b a (sep b a (emp b)) :=
  trans b _ _ _ (addUnit b a) (swap b (emp b) a)

theorem removeRight (a : A) : entails b (sep b a (emp b)) a :=
  trans b _ _ _ (swap b a (emp b)) (removeUnit b a)

theorem restore (frame : A) (access : entails b p (sep b (wand b x q) r))
    (arg : entails b r (sep b x frame)) : entails b p (sep b q frame) :=
  trans b _ _ _ access (trans b _ _ _ (mono b _ _ _ _ (refl b _) arg)
    (trans b _ _ _ (unassoc b _ _ _) (mono b _ _ _ _ (useWand b _ _) (refl b _))))

end

open Lean

/-- Expose function application without unfolding the logical operators. -/
partial def expose (e : Lean.Expr) : Lean.Expr :=
  let e := e.consumeMData
  -- Applying a public postcondition can reveal another lambda (a
  -- user predicate, then its BI arguments). Expose every such head
  -- redex while leaving the bodies of named predicates opaque.
  if e.isHeadBetaTarget true then
    expose (e.getAppFn.betaRev e.getAppRevArgs true)
  else match e with
  | .letE _ _ value body _ => expose (body.instantiate1 value)
  | .mdata _ inner => expose inner
  | _ => e

structure Mode where
  carrier : Lean.Expr
  bi : Lean.Expr

namespace Mode

def law (ctx : Mode) (name : Name) (args : Array Lean.Expr) : Lean.Expr :=
  mkAppN (mkApp2 (mkConst name) ctx.carrier ctx.bi) args

def quantified (ctx : Mode) (name : Name) (ty : Lean.Expr) (args : Array Lean.Expr) : Lean.Expr :=
  mkAppN (mkApp3 (mkConst name) ctx.carrier ty ctx.bi) args

def refl (c : Mode) (p : Lean.Expr) := c.law ``Alaya.BI.refl #[p]

def trans (c : Mode) (p q r first second : Lean.Expr) :=
  c.law ``Alaya.BI.trans #[p,q,r,first,second]

def sep (c : Mode) (p q : Lean.Expr) := c.law ``Alaya.BI.sep #[p,q]

def emp (c : Mode) := c.law ``Alaya.BI.emp #[]

structure Selection where
  selected : Lean.Expr
  frame : Lean.Expr
  proof : Lean.Expr

private abbrev Choose := Selection → MetaM (Option Selection)
abbrev Equate := Lean.Expr → Lean.Expr → MetaM (Option Lean.Expr)

/-- Visit each occurrence once, retaining a proof of its exact frame.
The caller decides whether the rest of the selection can use that frame. -/
private partial def visit (c : Mode) (p : Lean.Expr) (choose : Choose)
    (root := true) : MetaM (Option Selection) := do
  let p := expose p
  if root then
    if let some a ← choose ⟨p,c.emp,c.law ``whole #[p]⟩ then return some a
  unless p.isAppOfArity ``Alaya.BI.sep 4 do return none
  let left := expose p.appFn!.appArg!
  let right := expose p.appArg!
  if let some a ← choose ⟨left,right,c.refl p⟩ then return some a
  if let some a ← choose ⟨right,left,c.law ``swap #[left,right]⟩ then return some a
  let underLeft := fun (s : Selection) =>
    choose ⟨s.selected,c.sep s.frame right,
      c.law ``selectLeft #[left,right,s.selected,s.frame,s.proof]⟩
  if let some a ← c.visit left underLeft false then return some a
  let underRight := fun (s : Selection) =>
    choose ⟨s.selected,c.sep left s.frame,
      c.law ``selectRight #[left,right,s.selected,s.frame,s.proof]⟩
  c.visit right underRight false

def focus (c : Mode) (test : Lean.Expr → MetaM Bool) (p : Lean.Expr) :
    MetaM (Option Selection) :=
  c.visit p fun candidate => do
    return if ← test candidate.selected then some candidate else none

/-- The spatial input suggested by a goal. An empty fact needs no
resource, but still needs a proof. A plain pure assertion is not a unit
in an arbitrary BI and remains an occurrence. -/
partial def footprint (c : Mode) (goal : Lean.Expr) : Lean.Expr :=
  let q := expose goal
  if q.isAppOfArity ``Alaya.BI.emptyFact 3 then c.emp
  else if q.isAppOfArity ``Alaya.BI.sep 4 then
    let x := c.footprint q.appFn!.appArg!
    let y := c.footprint q.appArg!
    if x == c.emp then y else if y == c.emp then x else c.sep x y
  else q

/-- Inferring an argument from one occurrence is provisional until all
the other requested occurrences fit. A failed choice must release both
the selected occurrence and its mathematical metavariable assignments. -/
private partial def selectWith (c : Mode) (p target : Lean.Expr) (equate : Option Equate) (next : Choose) :
    MetaM (Option Selection) := do
  let state ← saveState
  let attempt := fun (candidate : Selection) => do
    if ← Meta.isDefEq target candidate.selected then
      if let some a ← next candidate then return some a
    state.restore
    return none
  if let some a ← c.visit p attempt then return some a
  if let some equal := equate then
    let transport := fun (s : Selection) => do
      if let some eq ← equal s.selected target then
        let use := c.law ``ofEq #[s.selected,target,eq]
        let moved := c.law ``mono #[s.selected,target,s.frame,s.frame,use,c.refl s.frame]
        let proof := c.trans p (c.sep s.selected s.frame) (c.sep target s.frame) s.proof moved
        if let some a ← next ⟨target,s.frame,proof⟩ then return some a
      state.restore
      return none
    if let some a ← c.visit p transport then return some a
  let t := expose target
  if ← Meta.isDefEq t c.emp then
    if let some a ← next ⟨c.emp,p,c.law ``addUnit #[p]⟩ then return some a
    state.restore
  unless t.isAppOfArity ``Alaya.BI.sep 4 do return none
  let (x,y) := (t.appFn!.appArg!,t.appArg!)
  c.selectWith p x equate fun first =>
    c.selectWith first.frame y equate fun rest =>
      next ⟨t,rest.frame,c.law ``selectPair
        #[p,y,x,first.frame,rest.frame,first.proof,rest.proof]⟩

/-- Select a subproduct even when its components are separated by a
frame. Reassociation and each exchange are witnessed by BI theorems. -/
def select (c : Mode) (p target : Lean.Expr) (equate : Option Equate := none) :
    MetaM (Option Selection) :=
  c.selectWith p target equate fun s => pure (some s)

/-- Match a product without weakening. An optional equality procedure
can rewrite an occurrence, but cannot replace it by an unrelated assertion.
Definitional matches are preferred before asking for equality evidence. -/
partial def align (c : Mode) (p q : Lean.Expr)
    (equate : Equate := fun _ _ => pure none)
    (prove : Lean.Expr → MetaM (Option Lean.Expr) := fun _ => pure none) :
    MetaM (Option Lean.Expr) := do
  if ← Meta.isDefEq p q then return some (c.refl p)
  let q := expose q
  let p := expose p
  if q.isAppOfArity ``Alaya.BI.emptyFact 3 && (← Meta.isDefEq p c.emp) then
    if let some h ← prove q.appArg! then
      return some (c.law ``emptyIntro #[q.appArg!,h])
  if q.isAppOfArity ``Alaya.BI.sep 4 then
    let x := q.appFn!.appArg!
    let y := q.appArg!
    let part ← match ← c.select p x with
      | some split => pure (some split)
      | none => do
        let needed := c.footprint x
        if needed != expose x then c.select p needed
        else c.focus (fun a => do return (← equate a x).isSome) p
    if let some split := part then
      if let some left ← c.align split.selected x equate prove then
        if let some right ← c.align split.frame y equate prove then
          return some (c.trans p (c.sep split.selected split.frame) q split.proof
            (c.law ``mono #[split.selected,x,split.frame,y,left,right]))
  if p.isAppOfArity ``Alaya.BI.sep 4 then
    let x := p.appFn!.appArg!
    let y := p.appArg!
    if ← Meta.isDefEq x c.emp then
      if let some h ← c.align y q equate prove then
        return some (c.trans p y q (c.law ``removeUnit #[y]) h)
    if ← Meta.isDefEq y c.emp then
      if let some h ← c.align x q equate prove then
        return some (c.trans p x q (c.law ``removeRight #[x]) h)
  if let some eq ← equate p q then
    return some (c.law ``ofEq #[p,q,eq])
  return none

/-- Discharge a restoration obligation with the actual resource. If the
caller supplies equality evidence, it must justify every transported
occurrence, including a value learned from a callee's postcondition. -/
def restore? (c : Mode) (p : Lean.Expr) (equate : Option Equate := none) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let find := fun (s : Selection) => do
    let w := s.selected
    unless w.isAppOfArity ``wand 4 do return none
    let x := w.appFn!.appArg!
    let q := w.appArg!
    let some ⟨_,frame,arg⟩ ← c.select s.frame x equate | return none
    let proof := c.law ``restore #[p,q,x,s.frame,frame,s.proof,arg]
    return some (Selection.mk q frame proof)
  let some ⟨q,frame,proof⟩ ← c.visit p find | return none
  if ← Meta.isDefEq frame c.emp then
    return some (q,c.trans p (c.sep q c.emp) q proof (c.law ``removeRight #[q]))
  return some (c.sep q frame,proof)

end Mode
end Alaya.BI
