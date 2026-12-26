import Svr.Proof.Surface.Theorem

/-! From an actual successful return of the pinned Alaya validator to a
whole proof program. We expose the Lean definition of MetaM down to its
EST result. State references, the kernel and primitives are left opaque. -/
namespace Svr.Proofs.Acceptance
open Lean Alaya Alaya.Proof

abbrev World := Void IO.RealWorld

structure Session where
  mctx : Meta.Context
  mref : IO.Ref Meta.State
  core : Core.Context
  cref : IO.Ref Core.State

def Runs (s : Session) (act : MetaM α) (before : World) (a : α) (after : World) : Prop :=
  act s.mctx s.mref s.core s.cref before = EST.Out.ok a after

variable {s : Session} {w w' : World} {a : α} {b : β}

theorem pure_ok {b : α} (h : Runs s (pure a) w b w') : a = b ∧ w = w' := by
  change EST.Out.ok (ε := Lean.Exception) a w = .ok b w' at h
  cases h
  exact ⟨rfl,rfl⟩

theorem bind_ok {x : MetaM α} {k : α → MetaM β} (h : Runs s (x >>= k) w b w') :
    ∃ a u, Runs s x w a u ∧ Runs s (k a) u b w' := by
  change EST.bind (x s.mctx s.mref s.core s.cref)
    (fun a => k a s.mctx s.mref s.core s.cref) w = .ok b w' at h
  unfold EST.bind at h
  split at h
  · rename_i a u ok
    exact ⟨a, u, ok, h⟩
  · cases h

variable {c : Specification} {i : Input} {d : Proof.Certificate}
    {name : Lean.Name} {decl : Declaration}

structure Checked (c : Specification) (i : Input) (d : Proof.Certificate) : Prop where
  compilation : c.Compiled i d
  allowed : ∃ table, i.basis.env.authorize c.allowed = .ok table
  typed : ∃ reg, i.basis.env.registry (c.claim i) = .ok reg ∧
    ∃ judgment, i.ambient.check reg.resolver c.law.params c.law.statement = .ok judgment

theorem candidate_checked
    (h : Runs s (Alaya.Proof.candidate i.basis.env (c.claim i) d name) w (.ok decl) w') :
    Checked c i d := by
  unfold Alaya.Proof.candidate at h
  split at h
  · cases (pure_ok h).1
  · rename_i reg registry
    split at h
    · cases (pure_ok h).1
    · rename_i typed
      split at h
      · cases (pure_ok h).1
      · obtain ⟨_,u,_,h⟩ := bind_ok h
        obtain ⟨tr,_,_,h⟩ := bind_ok h
        split at h
        · cases (pure_ok h).1
        · refine ⟨⟨reg,tr,_,_,registry,by assumption⟩, ?_, reg,registry,?_⟩
          · exact ⟨_,by assumption⟩
          · cases typedResult : i.ambient.check reg.resolver c.law.params c.law.statement with
            | ok j => exact ⟨j, rfl⟩
            | error e => exact (typed e typedResult).elim

theorem validated_checked
    (h : Runs s (Alaya.Proof.validate i.basis.env (c.claim i) d name) w (.ok decl) w') :
    Checked c i d := by
  unfold Alaya.Proof.validate at h
  obtain ⟨result,_,made,h⟩ := bind_ok h
  cases result with
  | error e => cases (pure_ok h).1
  | ok _ => exact candidate_checked made

theorem validated_compiled
    (h : Runs s (Alaya.Proof.validate i.basis.env (c.claim i) d name) w (.ok decl) w') :
    c.Compiled i d := (validated_checked h).compilation

theorem wellFormed
    (linked : i.check c.law = .ok ()) (pureLaw : c.law.decreases = none)
    (h : Runs s (Alaya.Proof.validate i.basis.env (c.claim i) d name) w (.ok decl) w') :
    c.WellFormed i :=
  let checked := validated_checked h
  ⟨linked, pureLaw, checked.allowed, checked.typed⟩

def effect (s : Session) (x : MetaM α) (w : World) :=
  x s.mctx s.mref s.core s.cref w

theorem through {x y : MetaM α} (k : α → MetaM β) (h : effect s x w = effect s y w') :
    effect s (x >>= k) w = effect s (y >>= k) w' := by
  change EST.bind _ _ _ = EST.bind _ _ _
  unfold EST.bind
  unfold effect at h
  rw [h]

theorem next {x : MetaM α} (k : α → MetaM β) (h : Runs s x w a w') :
    effect s (x >>= k) w = effect s (k a) w' :=
  through (s := s) (x := x) (y := pure a) (w := w) (w' := w') k h

theorem installed
    (h : Runs s (Alaya.Proof.validate i.basis.env (c.claim i) d (name ++ `judgment))
      w (.ok decl) w') :
    effect s (install i.basis.env (c.claim i) d c.law.id name) w =
    effect s (publishJudgment i.basis.env (c.claim i) c.law.id name decl) w' := by
  unfold install
  rw [next _ h]

/-- The remaining work after validating d. No second Alaya proof and
no additional permissions. Export and accounting can still fail, e.g.
if the destination namespace is occupied. -/
def publishRoot (i : Input) (c : Specification) (loc : Specification.Locations)
    (d : Proof.Certificate) (name : Name) (decl : Declaration) :
    MetaM (Rule × List Answer) := do
  let o := c.root i loc (Alaya.Evidence.quoteProof d)
  let t := Plan.direct o none
  let r ← publishJudgment i.basis.env (c.claim i) c.law.id name decl
  certifyCoverage i.basis.env.baseName t.goals [name,name] (name ++ `complete)
  return (r,[Answer.mk c.law.id d])

def publish (i : Input) (c : Specification) (loc : Specification.Locations)
    (d : Proof.Certificate) (name : Name) (decl : Declaration) :
    MetaM (Rule × List Answer) := do
  let o := c.root i loc (Alaya.Evidence.quoteProof d)
  let result ← publishRoot i c loc d name decl
  certifySource i (c.program loc (Alaya.Evidence.quoteProof d)) (.direct o none) [(0,o)] name
  return result

theorem after_validation (loc : Specification.Locations)
    (h : Runs s (Alaya.Proof.validate i.basis.env (c.claim i) d (name ++ `judgment))
      w (.ok decl) w') :
    effect s (c.replay i loc (Alaya.Evidence.quoteProof d) d name) w =
      effect s (publish i c loc d name decl) w' := by
  unfold Specification.replay publish publishRoot installRoot
  dsimp only
  apply through
  apply through
  exact installed h

/-- Start from an actual successful validator action rather than a
compile witness. The same state transition is the first step of replay.
All program planning and reconciliation is discharged constructively. -/
theorem complete (loc : Specification.Locations)
    (linked : i.check c.law = .ok ()) (pureLaw : c.law.decreases = none)
    (h : Runs s (Alaya.Proof.validate i.basis.env (c.claim i) d (name ++ `judgment))
      w (.ok decl) w') :
    ∃ p e action, c.Realizes i d loc p e ∧
      review i p none name = .ok (.direct (c.root i loc e) none, action) ∧
      effect s action w = effect s (publish i c loc d name decl) w' := by
  have ok := Specification.construct loc (wellFormed linked pureLaw h) (validated_compiled h)
  exact ⟨_, _, _, ok, ok.checker name, after_validation loc h⟩

theorem text_complete
    (linked : i.check c.law = .ok ()) (pureLaw : c.law.decreases = none)
    (named : Rust.representable c = true)
    (h : Runs s (Alaya.Proof.validate i.basis.env (c.claim i) d (name ++ `judgment))
      w (.ok decl) w') :
    ∃ p e action, Rust.parseAs c (Rust.source c d) = .ok p ∧
      c.Realizes i d (Rust.sites c) p e ∧
      Rust.verify i c (Rust.source c d) name =
        .ok (.direct (c.root i (Rust.sites c) e) none, action) ∧
      effect s action w = effect s (publish i c (Rust.sites c) d name decl) w' := by
  have ok := Specification.construct (Rust.sites c) (wellFormed linked pureLaw h) (validated_compiled h)
  have parsed := Rust.parse_source named ok.exact_proof
  exact ⟨_, _, _, parsed, ok, by rw [Rust.verify, parsed]; exact ok.checker name,
    after_validation _ h⟩

run_meta Svr.audit [``pure_ok, ``bind_ok, ``candidate_checked, ``validated_checked, ``validated_compiled,
  ``wellFormed, ``through, ``next, ``installed, ``after_validation, ``complete, ``text_complete]
#print axioms validated_compiled
#print axioms complete
#print axioms text_complete

end Svr.Proofs.Acceptance
