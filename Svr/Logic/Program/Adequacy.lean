import Svr.Logic.Program.Contract
import Noel.Program.Adequacy
import Alaya.Language.Audit

/-! A compatible initial heap can contain any disjoint caller data.
We bootstrap its authority and just the client's resources, then apply
Noel total adequacy to the public rule. -/
namespace Svr.Logic.Spatial
open Svr.Semantics.Boundary
open Svr.Semantics (Image)
open Noel Ghost Jingle.Std Connectives
open scoped Noel.Logic
open Svr.Spec
open Memory (Piece Room Supplies heapName)

abbrev Compatible (i : Image) (a : Arguments) (h : Svr.Semantics.Radium.Heap) :=
  Supplies i.body.cfg.signature h a.lent a.input ∧ Room h i.cost

theorem inhabit [m : Model] {h : Svr.Semantics.Radium.Heap} {p : Piece}
    (good : Piece.Valid h p) (client : p.allows (.authority h)) :
    ∃ r, ((Vault.model resources).pool ⊤ ∗ₙ world.state h ∗ₙ Memory.owns resources p).holds r := by
  let whole := (Piece.auth h).join p
  have ok : RA.valid whole := Piece.valid_auth.mpr ⟨good,client⟩
  have valid := (component_valid (s := resources) heapName whole).mpr ok
  refine ⟨⟨_,Vault.start_valid valid⟩,?_⟩
  have split : Vault.userOwn (s := resources) (component heapName whole) ⊢ₙ
      world.state h ∗ₙ Memory.owns resources p := by
    change _ ⊢ₙ Memory.interp resources h ∗ₙ _
    rw [Memory.interp,Memory.owns_join,Memory.owns,own_plain]
  exact BI.sep_mono_right split _ (Vault.start_pool (Vault.denote (s := resources)) valid)

/-- Every model, mask, admissible stack reservation and caller footprint
can use the same proof. The canonical launch is needed only to derive
the executable interface from the open rule. -/
structure FrameTheorem (i : Image) (api : PublicSpec) : Prop where
  signature : i.body.cfg.signature = api.signature
  prepare : ∀ s, api.contract.pre s → ∃ o, Svr.Semantics.ownInputs i.body.cfg.signature s = some o ∧
    Compatible i ⟨s,o.fields⟩ o.heap
  rule : ∀ [_m : Model] n G, i.cost ≤ n → (∀ h, G h → Room h n) →
    Satisfies i (traced i api n G)

def Total (i : Image) (api : PublicSpec) : Prop :=
  ∀ a : Arguments, api.contract.pre a.input → ∀ h, Compatible i a h →
    lang.Total (.call i a) h (fun r => CallTrace i a (· = h) r ∧ api.contract.post a.input r.observation ∧
      Memory.ReturnsValue api.signature a.lent r)

variable {image : Image} {api : PublicSpec}

theorem frameTheorem (p : Provides image api) : FrameTheorem image api := by
  refine ⟨p.signature,?_,fun [_] _ _ le cap => verified p le cap⟩
  intro s pre
  exact Memory.prepare p.checked p.enough (s := s)
    (by rw [p.signature]; exact pre.1) (by rw [p.signature]; exact pre.2.1)

theorem total (frame : FrameTheorem image api) : Total image api := by
  intro a input h ok
  letI : Model := standardModel
  have loans : Supplies api.signature h a.lent a.input := frame.signature ▸ ok.1
  have accept : Accepts api a := ⟨input,loans.types,loans.placed⟩
  have valid : Piece.Valid h (.bundle (· = h) a.lent (inputs api a)) :=
    Piece.valid_bundle.mpr ⟨rfl,loans.ready,loans.contents⟩
  obtain ⟨r,hr⟩ := inhabit valid Piece.client
  refine total_adequacy (Vault.model resources) world ⟨r,?_⟩
  have proof := (frame.rule image.cost (· = h) (Nat.le_refl _) (by rintro _ rfl; exact ok.2)).call a ⊤
  simp only [traced,(BI.pure_emp accept).to_eq,BI.emp_sep.to_eq] at proof
  refine BI.sep_mono_right (BI.sep_mono_right (Complete.trans proof (mono ?_))) _ hr
  intro v
  exact Complete.trans (BI.sep_mono_right BIAffine.drop) BI.sep_emp.mp

/-- Read the functional result from progress and well-foundedness of
the actual thread pool. This works even if a step may spawn threads. -/
theorem outcome {e : Expr} {h : Svr.Semantics.Radium.Heap} {φ : Output → Prop}
    (t : lang.Total e h φ) : ∃ r, φ r := by
  suffices aux : ∀ x : lang.Config, Acc lang.Descends x →
      ∀ a ts env, x = (a :: ts,env) → lang.Reach [e] h (a :: ts) env → ∃ r, φ r by
    exact aux _ t.terminates e [] h rfl .refl
  intro x acc
  induction acc with
  | intro x _ ih =>
    intro a ts env eq reach
    subst x
    rcases t.progress reach a (by simp) with ⟨r,value⟩ | ⟨d,u,fs,step⟩
    · exact ⟨r,t.result reach value⟩
    · have next : lang.PoolStep (a :: ts) env (d :: (ts ++ fs)) u :=
        Noel.Language.PoolStep.schedule [] ts step
      exact ih (d :: (ts ++ fs),u) next d (ts ++ fs) u rfl (.more reach next)

theorem Total.result (t : Total image api) (frame : FrameTheorem image api)
    (x : Values) (input : api.contract.pre x) :
    ∃ r, Execution image x r ∧ api.contract.post x r := by
  obtain ⟨o,startup,ok⟩ := frame.prepare x input
  obtain ⟨r,⟨initial,h,loans,m,final,eq,checked,start,trace,_⟩,post,_⟩ :=
    outcome (t ⟨x,o.fields⟩ input _ ok)
  subst h
  change Svr.Semantics.start image o.heap o.fields x = some m at start
  exact ⟨r.observation,⟨initial,loans,m,final,r.pointer,checked,by simp [Svr.Semantics.Image.launch,startup,start],trace⟩,post⟩

run_meta Alaya.Language.audit [``LifetimeLogic.Authority.fresh, ``LifetimeLogic.Authority.transition,
  ``LifetimeLogic.Authority.replay_frame, ``acquireAccount, ``Authorized.update, ``Observations.update,
  ``instruction, ``compute, ``Triple.step, ``Triple.bind, ``Instruction.call, ``StmtWP.invoke,
  ``Memory.update, ``Memory.pointsTo_exclusive, ``Memory.allocation_distinct, ``Memory.fields_append,
  ``Memory.Names.unique, ``Memory.DeliveryFits.deliver, ``Satisfies.sequence, ``Satisfies.frame, ``Satisfies.consequence, ``verified, ``typed,
  ``frameTheorem, ``pureFrame, ``inhabit, ``total, ``outcome, ``Total.result]

end Svr.Logic.Spatial
