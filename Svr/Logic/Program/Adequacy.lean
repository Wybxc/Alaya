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

def Terminates (i : Image) (api : PublicSpec) (a : Arguments) (h : Svr.Semantics.Radium.Heap) :=
  lang.Total (.call i a) h (fun r => CallTrace i a (· = h) r ∧ api.contract.post a.input r.observation ∧
    Memory.ReturnsValue api.signature a.lent r)

def Total (i : Image) (api : PublicSpec) : Prop :=
  ∀ a : Arguments, api.contract.pre a.input → ∀ h, Compatible i a h → Terminates i api a h

variable {image : Image} {api : PublicSpec}

theorem frameTheorem (p : Provides image api) : FrameTheorem image api := by
  refine ⟨p.signature,?_,fun [_] _ _ le cap => verified p le cap⟩
  intro s pre
  exact Memory.prepare (image := image) (n := image.cost) p.checked p.enough (s := s)
    (by rw [p.signature]; exact pre.1) (by rw [p.signature]; exact pre.2.1)

private theorem fromCall {n : Nat} {a : Arguments} {h : Svr.Semantics.Radium.Heap}
    (input : api.contract.pre a.input) (loans : Supplies api.signature h a.lent a.input)
    (rule : ∀ [_m : Model], (traced image api n (· = h)).pre a ⊢ₙ
      twp world ⊤ (.call image a) ((traced image api n (· = h)).post a)) :
    Terminates image api a h := by
  letI : Model := standardModel
  have accept : Accepts api a := ⟨input,loans.types,loans.placed⟩
  have valid : Piece.Valid h (.bundle (· = h) a.lent (inputs api a)) :=
    Piece.valid_bundle.mpr ⟨rfl,loans.ready,loans.contents⟩
  obtain ⟨r,hr⟩ := inhabit valid Piece.client
  refine total_adequacy (Vault.model resources) world ⟨r,?_⟩
  have proof := @rule standardModel
  simp only [traced,(BI.pure_emp accept).to_eq,BI.emp_sep.to_eq] at proof
  refine BI.sep_mono_right (BI.sep_mono_right (Complete.trans proof (mono ?_))) _ hr
  intro v
  exact Complete.trans (BI.sep_mono_right BIAffine.drop) BI.sep_emp.mp

/-- Adequacy for a single invocation with a caller-supplied budget.
No static bound on the entire call graph is needed. -/
theorem totalAt {n : Nat} {a : Arguments} {h : Svr.Semantics.Radium.Heap}
    (sig : image.body.cfg.signature = api.signature)
    (input : api.contract.pre a.input) (loans : Supplies api.signature h a.lent a.input)
    (space : Room h n) (run : Invoke image a.input (api.contract.post a.input) n) :
    Terminates image api a h :=
  fromCall (n := n) input loans fun [_] =>
    tracedAt sig (fun _ => run) (by rintro _ rfl; exact space)

theorem total (frame : FrameTheorem image api) : Total image api := by
  intro a input h ok
  exact fromCall (n := image.cost) input (frame.signature ▸ ok.1) fun [_] =>
    (frame.rule image.cost (· = h) (Nat.le_refl _) (by rintro _ rfl; exact ok.2)).call a ⊤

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

/-- Discard the native result and the caller's addresses only at
the mathematical execution boundary. -/
theorem Terminates.result {x : Values} {o : Svr.Semantics.Owners}
    (t : Terminates image api ⟨x,o.fields⟩ o.heap)
    (startup : Svr.Semantics.ownInputs image.body.cfg.signature x = some o) :
    ∃ r, Execution image x r ∧ api.contract.post x r := by
  obtain ⟨r,⟨initial,h,loans,m,final,eq,checked,start,trace,_⟩,post,_⟩ := outcome t
  subst h
  change Svr.Semantics.start image o.heap o.fields x = some m at start
  exact ⟨r.observation,⟨initial,loans,m,final,r.pointer,checked,
    by simp [Svr.Semantics.Image.launch,startup,start],trace⟩,post⟩

theorem Total.result (t : Total image api) (frame : FrameTheorem image api)
    (x : Values) (input : api.contract.pre x) :
    ∃ r, Execution image x r ∧ api.contract.post x r := by
  obtain ⟨o,startup,ok⟩ := frame.prepare x input
  exact (t ⟨x,o.fields⟩ input _ ok).result startup

theorem executeAt {x : Values} {n : Nat} (sig : image.body.cfg.signature = api.signature)
    (checked : Memory.WellFormed image.body)
    (space : Room .empty (Svr.Semantics.objectCost image.body.cfg.signature.owners + n))
    (input : api.contract.pre x) (run : Invoke image x (api.contract.post x) n) :
    ∃ r, Execution image x r ∧ api.contract.post x r := by
  obtain ⟨o,startup,args,room⟩ := Memory.prepare (image := image) (s := x) checked space
    (by rw [sig]; exact input.1) (by rw [sig]; exact input.2.1)
  exact (totalAt (api := api) (image := image) (a := ⟨x,o.fields⟩)
    sig input (sig ▸ args) room run).result startup

run_meta Alaya.Language.audit [``LifetimeLogic.Authority.fresh, ``LifetimeLogic.Authority.transition,
  ``LifetimeLogic.Authority.replay_frame, ``acquireAccount, ``Authorized.update, ``Observations.update,
  ``instruction, ``compute, ``Triple.step, ``Triple.bind, ``Triple.frame, ``Exposable.expose,
  ``Exposable.collect, ``Partition.frame, ``Instruction.call, ``StmtWP.invoke,
  ``Memory.update, ``Memory.pointsTo_exclusive, ``Memory.allocation_distinct, ``Memory.fields_append,
  ``Memory.Names.unique, ``Memory.DeliveryFits.deliver, ``Satisfies.sequence, ``Satisfies.frame, ``Satisfies.consequence, ``verified, ``typed,
  ``Triple.loop, ``StmtWP.loop, ``Invoke.recursive, ``Satisfies.recursive, ``typedBy_rule, ``totalAt, ``executeAt,
  ``frameTheorem, ``pureFrame, ``inhabit, ``total, ``outcome, ``Total.result]

end Svr.Logic.Spatial
