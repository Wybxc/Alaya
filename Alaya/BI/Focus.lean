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
  let e := e.consumeMData.headBeta
  match e with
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

partial def focus (c : Mode) (test : Lean.Expr → MetaM Bool) (p : Lean.Expr) :
    MetaM (Option Selection) := do
  let p := expose p
  if ← test p then return some ⟨p,c.emp,c.law ``whole #[p]⟩
  unless p.isAppOfArity ``Alaya.BI.sep 4 do return none
  let left := expose p.appFn!.appArg!
  let right := expose p.appArg!
  if ← test left then return some ⟨left,right,c.refl p⟩
  if ← test right then return some ⟨right,left,c.law ``swap #[left,right]⟩
  if let some ⟨x,r,h⟩ ← c.focus test left then
    return some ⟨x,c.sep r right,c.law ``selectLeft #[left,right,x,r,h]⟩
  if let some ⟨x,r,h⟩ ← c.focus test right then
    return some ⟨x,c.sep left r,c.law ``selectRight #[left,right,x,r,h]⟩
  return none

/-- Select a subproduct even when its components are separated by a
frame. Reassociation and each exchange are witnessed by BI theorems. -/
partial def select (c : Mode) (p target : Lean.Expr) : MetaM (Option Selection) := do
  if let some pick ← c.focus (Meta.isDefEq target) p then return some pick
  let t := expose target
  if ← Meta.isDefEq t c.emp then return some ⟨c.emp,p,c.law ``addUnit #[p]⟩
  unless t.isAppOfArity ``Alaya.BI.sep 4 do return none
  let (x,y) := (t.appFn!.appArg!,t.appArg!)
  let some first ← c.select p x | return none
  let some rest ← c.select first.frame y | return none
  return some ⟨t,rest.frame,c.law ``selectPair
    #[p,y,x,first.frame,rest.frame,first.proof,rest.proof]⟩

/-- Match a product without weakening. An optional equality procedure
can rewrite an occurrence, but cannot replace it by an unrelated assertion.
Definitional matches are preferred before asking for equality evidence. -/
partial def align (c : Mode) (p q : Lean.Expr)
    (equate : Lean.Expr → Lean.Expr → MetaM (Option Lean.Expr) := fun _ _ => pure none) :
    MetaM (Option Lean.Expr) := do
  if ← Meta.isDefEq p q then return some (c.refl p)
  let q := expose q
  let p := expose p
  if q.isAppOfArity ``Alaya.BI.sep 4 then
    let x := q.appFn!.appArg!
    let y := q.appArg!
    let part ← match ← c.focus (Meta.isDefEq x) p with
      | some split => pure (some split)
      | none => c.focus (fun a => do return (← equate a x).isSome) p
    if let some split := part then
      if let some left ← c.align split.selected x equate then
        if let some right ← c.align split.frame y equate then
          return some (c.trans p (c.sep split.selected split.frame) q split.proof
            (c.law ``mono #[split.selected,x,split.frame,y,left,right]))
  if p.isAppOfArity ``Alaya.BI.sep 4 then
    let x := p.appFn!.appArg!
    let y := p.appArg!
    if ← Meta.isDefEq x c.emp then
      if let some h ← c.align y q equate then
        return some (c.trans p y q (c.law ``removeUnit #[y]) h)
    if ← Meta.isDefEq y c.emp then
      if let some h ← c.align x q equate then
        return some (c.trans p x q (c.law ``removeRight #[x]) h)
  if let some eq ← equate p q then
    return some (c.law ``ofEq #[p,q,eq])
  return none

def restore? (c : Mode) (p : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let some ⟨w,r,h⟩ ← c.focus (fun a => pure (a.isAppOfArity ``wand 4)) p | return none
  let x := w.appFn!.appArg!
  let q := w.appArg!
  let some ⟨_,frame,arg⟩ ← c.select r x | return none
  let proof := c.law ``restore #[p,q,x,r,frame,h,arg]
  if ← Meta.isDefEq frame c.emp then
    return some (q,c.trans p (c.sep q c.emp) q proof (c.law ``removeRight #[q]))
  return some (c.sep q frame,proof)

end Mode
end Alaya.BI
