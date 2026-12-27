import Alaya.Language.Surface.Module
import Alaya.Language.Signature

/-! Rust identifiers and reconciliation of independently parsed evidence with
the program and source locations proposed by the host. -/
namespace Alaya.Language.Rust
open Alaya Alaya.Proof Alaya.Evidence Alaya.Evidence.Surface

private def reserved : List String := [
  "as","break","const","continue","crate","else","enum","extern","false","fn","for","if",
  "impl","in","let","loop","match","mod","move","mut","pub","ref","return","self","Self",
  "static","struct","super","trait","true","type","unsafe","use","where","while","async",
  "await","dyn","abstract","become","box","do","final","macro","override","priv","typeof",
  "unsized","virtual","yield","try","gen","_"]

def identifier (s : String) : Bool :=
  match s.toList with
  | [] => false
  | ch::cs => (ch.isAlpha || ch == '_') && !reserved.contains s &&
    cs.all fun c => c.isAlpha || c.isDigit || c == '_'

/-- This printer is deliberately for flat public modules. The restrictions
only concern the extra Rust rendering, not program completeness in Lean. -/
def representable (c : Specification) : Bool :=
  let d := c.law
  let args := d.args.map Prod.fst
  let facts := (d.requires.map Prod.fst).filter (!·.isEmpty)
  match d.id.splitOn "::" with
  | [m,f] =>
    identifier m && identifier f && d.decreases.isNone &&
    decide args.Nodup && decide facts.Nodup && facts.all identifier &&
    args.all fun x => identifier x && x != "result" &&
      !(x.startsWith "v" && (x.drop 1).toString.toNat?.isSome)
  | _ => false

deriving instance DecidableEq for Law, Hint

/-- Check the *actual* Rust lowering, including both sites and the whole
expression. No theorem is created by the comparison. -/
def compareLowering (c : Specification) (decoded : Except String Program) (book : Book) :
    Except String Program := do
  let p ← decoded
  let [q] := book.programs | throw "source: expected one public theorem"
  unless book.exports = [c.law.id] ∧ (c.law.id.splitOn "::").head? = some book.moduleId do
    throw "source: wrong module or exports"
  let .contract s h := p.code | throw "source: expected a proof"
  let .contract t k := q.code | throw "source: different proof program"
  unless p.site = q.site ∧ p.law = q.law ∧ s = t ∧ h = k do
    throw "source: Rust lowering differs from the fixed theorem"
  return q

theorem compared {c : Specification} {decoded : Except String Program} {book : Book} {q : Program}
    (h : compareLowering c decoded book = .ok q) :
    book.programs = [q] ∧ decoded = .ok q := by
  unfold compareLowering at h
  cases parsed : decoded with
  | error msg => simp only [parsed, Bind.bind, Except.bind] at h; cases h
  | ok p =>
    simp only [parsed, Bind.bind, Except.bind] at h
    split at h
    · rename_i candidate one
      split at h
      · split at h
        · rename_i s hint left
          split at h
          · rename_i t other right
            split at h
            · rename_i same
              obtain ⟨a,b,rfl,rfl⟩ := same
              have equal : p = candidate := by
                cases p
                cases candidate
                simp_all only
              cases h
              exact ⟨one,congrArg Except.ok equal⟩
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h

run_meta Alaya.Language.audit [``compared]

def single (c : Specification) (p : Program) : Book :=
  ⟨(c.law.id.splitOn "::").head?.getD "", [c.law.id], [p]⟩

theorem compare_single {c : Specification} (named : representable c = true)
    (loc : Specification.Locations) (e : Expression) :
    let p := c.program loc e
    compareLowering c (.ok p) (single c p) = .ok p := by
  have head : ∃ m, (c.law.id.splitOn "::").head? = some m := by
    dsimp only [representable] at named
    split at named
    · rename_i name id eq
      exact ⟨name,by rw [eq]; rfl⟩
    · contradiction
  obtain ⟨m,hm⟩ := head
  simp only [compareLowering, single, Bind.bind, Except.bind,
    Specification.program, hm, Option.getD_some, and_self, ↓reduceIte]
  rfl

end Alaya.Language.Rust
