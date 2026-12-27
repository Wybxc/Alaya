import Alaya.Proof.Kernel.Validate

/-! Postconditions of the actual validator. The state transition is an
equation about Lean's MetaM action. This API does not axiomatize the
kernel, the behaviour of primitives or the contents of IO references.
The checker has no dependency on this module. -/
namespace Alaya.Proof.Acceptance
open Lean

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

variable {env : Alaya.Proof.Environment} {claim : Claim} {d : Certificate}
  {name : Name} {decl : Declaration}

abbrev RuleTable := Std.TreeMap Alaya.Id Rule
abbrev RuleArguments := Std.TreeMap Alaya.Id (Rule × Lean.Expr)

/-- Structural compilation on the supplied judgment and certificate.
By itself this predicate makes no claim about the provenance of rules. -/
def Compiled (env : Alaya.Proof.Environment) (claim : Claim) (d : Certificate) : Prop :=
  ∃ (reg : ValidRegistry env.model) (tr : Translation) (rules : RuleArguments) (value : Lean.Expr),
    env.registry claim = .ok reg ∧ compile reg.resolver tr claim rules d = .ok value

/-- Stable facts for clients that need only the pure checks. -/
structure Checked (env : Alaya.Proof.Environment) (claim : Claim) (d : Certificate) : Prop where
  compilation : Compiled env claim d
  allowed : ∃ table, env.authorize claim.allowed = .ok table
  typed : ∃ reg, env.registry claim = .ok reg ∧
    ∃ judgment, claim.context.check reg.resolver claim.params claim.target = .ok judgment

/-- This action must coincide definitionally with the rule loop in
`candidate`. It starts with an empty map and consumes the authorized table. -/
def loadRules (table : RuleTable) : MetaM RuleArguments :=
  forIn table (∅ : RuleArguments) fun (id, rule) allowed => do
    let info ← getConstInfo rule.theoremName
    let proof := mkConst info.name (info.levelParams.map fun _ => Level.zero)
    return .yield (allowed.insert id (rule, proof))

/-- A single run relates all intermediate results. In particular the
compiler consumes the very rules selected above and its proof becomes
the value of the declaration at the requested name. -/
def Built (s : Session) (env : Alaya.Proof.Environment) (claim : Claim) (d : Certificate)
    (name : Name) (w : World) (decl : Declaration) (w' : World) : Prop :=
  ∃ (reg : ValidRegistry env.model) (j : Judgment _ claim.params) (table : RuleTable)
      (rules : RuleArguments) (tr : Translation) (value ty : Lean.Expr) (u v : World),
    env.registry claim = .ok reg ∧
    claim.context.check reg.resolver claim.params claim.target = .ok j ∧
    env.authorize claim.allowed = .ok table ∧
    Runs s (loadRules table) w rules u ∧
    Runs s (Translation.build env claim) u tr v ∧
    compile reg.resolver tr claim rules d = .ok value ∧
    Runs s (Meta.mkAppM ``Claim.holds #[mkConst env.baseName, toExpr claim]) v ty w' ∧
    decl = .thmDecl { name, levelParams := [], type := ty, value }

/-- A kernel check returns a new Lean environment. `validate` does not
install the theorem into the caller's environment. -/
def KernelExtension (s : Session) (w : World) (decl : Declaration) (w' : World)
    (nextEnv : Lean.Environment) : Prop :=
  ∃ (leanEnv : Lean.Environment) (opts : Options) (u : World),
    Runs s getEnv w leanEnv u ∧ Runs s getOptions u opts w' ∧
    checkedExtension leanEnv opts decl = .ok nextEnv

def KernelChecked (s : Session) (w : World) (decl : Declaration) (w' : World) : Prop :=
  ∃ nextEnv, KernelExtension s w decl w' nextEnv

theorem candidate_built
    (h : Runs s (candidate env claim d name) w (.ok decl) w') :
    Built s env claim d name w decl w' := by
  unfold candidate at h
  split at h
  · cases (pure_ok h).1
  · rename_i reg registry
    split at h
    · cases (pure_ok h).1
    · rename_i typed
      split at h
      · cases (pure_ok h).1
      · rename_i table auth
        obtain ⟨rules,u,loaded,h⟩ := bind_ok h
        obtain ⟨tr,v,translated,h⟩ := bind_ok h
        split at h
        · cases (pure_ok h).1
        · rename_i value compiled
          obtain ⟨ty,z,app,h⟩ := bind_ok h
          obtain ⟨eq,rfl⟩ := pure_ok h
          cases eq
          cases wellTyped : claim.context.check reg.resolver claim.params claim.target with
          | error e => exact (typed e wellTyped).elim
          | ok j =>
            exact ⟨reg, j, table, rules, tr, value, ty, u, v, registry, wellTyped, auth,
              loaded, translated, compiled, app, rfl⟩

theorem Built.checked (h : Built s env claim d name w decl w') :
    Checked env claim d := by
  obtain ⟨reg, j, table, rules, tr, value, _, _, _, registry, typed, allowed,
    _, _, compiled, _, _⟩ := h
  exact ⟨⟨reg, tr, rules, value, registry, compiled⟩, ⟨table, allowed⟩,
    ⟨reg, registry, j, typed⟩⟩

theorem candidate_checked
    (h : Runs s (candidate env claim d name) w (.ok decl) w') :
    Checked env claim d :=
  (candidate_built h).checked

/-- The standalone checker and the publisher run exactly the same
validation, including the final kernel check. -/
theorem validated_stage :
    Runs s (validate env claim d name) w (.ok decl) w' ↔
      ∃ ready, Runs s (validateAndStage env claim d name) w (.ok (decl, ready)) w' := by
  unfold validate
  constructor
  · intro h
    obtain ⟨result,u,staged,h⟩ := bind_ok h
    obtain ⟨eq,rfl⟩ := pure_ok h
    rcases result with e | ⟨made, ready⟩
    · cases eq
    · cases eq
      exact ⟨ready, staged⟩
  · rintro ⟨ready,h⟩
    change effect _ _ _ = _
    rw [next _ h]
    rfl

/-- The publisher can only receive the actual checked successor for
the very declaration built from the certified claim. -/
theorem staged_trace {ready : Lean.Environment}
    (h : Runs s (validateAndStage env claim d name) w (.ok (decl,ready)) w') :
    ∃ u, Built s env claim d name w decl u ∧ KernelExtension s u decl w' ready := by
  unfold validateAndStage at h
  obtain ⟨result,u,made,h⟩ := bind_ok h
  cases result with
  | error e => cases (pure_ok h).1
  | ok decl' =>
    obtain ⟨leanEnv,v,gotEnv,h⟩ := bind_ok h
    obtain ⟨opts,z,gotOptions,h⟩ := bind_ok h
    split at h
    · rename_i nextEnv kernel
      obtain ⟨eq,rfl⟩ := pure_ok h
      cases eq
      exact ⟨u, candidate_built made, leanEnv, opts, v, gotEnv, gotOptions, kernel⟩
    · cases (pure_ok h).1

theorem validated_trace
    (h : Runs s (validate env claim d name) w (.ok decl) w') :
    ∃ u, Built s env claim d name w decl u ∧ KernelChecked s u decl w' := by
  obtain ⟨ready, h⟩ := validated_stage.mp h
  obtain ⟨u, built, checked⟩ := staged_trace h
  exact ⟨u, built, ready, checked⟩

theorem Built.candidate (h : Built s env claim d name w decl w') :
    Runs s (Alaya.Proof.candidate env claim d name) w (.ok decl) w' := by
  obtain ⟨reg, j, table, rules, tr, value, ty, u, v, registry, typed, auth, loaded,
    translated, compiled, app, rfl⟩ := h
  unfold Alaya.Proof.candidate
  simp only [registry, typed, auth]
  change effect _ _ _ = _
  erw [next _ loaded, next _ translated]
  simp only [compiled]
  rw [next _ app]
  rfl

/-- The trace characterizes success, without an extra unverified
premise on rule compilation or synthesis of the declaration. -/
theorem validated_iff :
    Runs s (validate env claim d name) w (.ok decl) w' ↔
    ∃ u, Built s env claim d name w decl u ∧ KernelChecked s u decl w' := by
  refine ⟨validated_trace, ?_⟩
  rintro ⟨u, built, nextEnv, leanEnv, opts, v, getE, getO, kernel⟩
  refine validated_stage.mpr ⟨nextEnv, ?_⟩
  unfold validateAndStage
  change effect _ _ _ = _
  rw [next _ built.candidate]
  dsimp only
  rw [next _ getE, next _ getO]
  simp only [kernel]
  rfl

theorem validated_checked
    (h : Runs s (validate env claim d name) w (.ok decl) w') :
    Checked env claim d := by
  obtain ⟨_, built, _⟩ := validated_trace h
  exact built.checked

theorem validated_compiled
    (h : Runs s (validate env claim d name) w (.ok decl) w') :
    Compiled env claim d := (validated_checked h).compilation

theorem validated_permitted
    (h : Runs s (validate env claim d name) w (.ok decl) w') :
    ∃ table, env.authorize claim.allowed = .ok table := (validated_checked h).allowed

theorem validated_typed
    (h : Runs s (validate env claim d name) w (.ok decl) w') :
    ∃ reg, env.registry claim = .ok reg ∧
      ∃ judgment, claim.context.check reg.resolver claim.params claim.target = .ok judgment :=
  (validated_checked h).typed

end Alaya.Proof.Acceptance
