import Svr.Logic.Program.Assertion

/-! Checked user specifications. Fixed Rust arguments retain their ABI
obligations. An additional arbitrary BI assertion can describe dynamically
many owned cells, pure ghost data, or resources of the client's model. -/
namespace Svr.Logic.Spatial
open Svr.Semantics Svr.Rust Svr.Spec Memory Noel Ghost Jingle.Std MaskedUpdate
open scoped Noel.Logic

structure Conditions (A : Type) where
  pre : Cells A → Values → A
  post : Cells A → Values → Values → A

namespace Conditions
open Boundary (Arguments Physical)

def fixed (sg : Svr.Rust.Signature) (a : Arguments) := a.lent.take sg.ownedTypes.length
def bases (sg : Svr.Rust.Signature) (a : Arguments) := a.lent.drop sg.ownedTypes.length

def Accepts (sg : Svr.Rust.Signature) (a : Arguments) :=
  fits a.input 0 sg.inputs ∧ a.input.data.length = sg.inputs.length ∧
  (fixed sg a).map Field.type = sg.ownedTypes ∧ Placed sg.owners (fixed sg a) ∧
  (bases sg a).map Field.type = sg.slices

/-- Audit of the actual execution, including entry and discharge of all
lifetime accounts. The spatial conclusion describes the changed bytes. -/
structure Trace (i : Image) (a : Arguments) (G : Radium.Heap → Prop) (r : Output)
    (effect : HeapEffect := .stable) : Prop where
  initial : LifetimeLogic.Trace [] (acquire i.body) (roots i.body)
  run : ∃ h loans m t, G h ∧ validateSchedule i.body loans = .ok () ∧
    start i h a.lent a.input = some m ∧
    Audited m [⟨loans,roots i.body⟩] ⟨.returning r [],t⟩ [] ∧ EffectBound effect h h t

variable [m : Model] {i : Image} {sg : Svr.Rust.Signature} {a : Arguments}
  {n : Nat} {G : Radium.Heap → Prop} {api : Conditions SpatialProp} {effect : HeapEffect}

def entry (api : Conditions SpatialProp) (sg : Svr.Rust.Signature)
    (G : Radium.Heap → Prop) (a : Arguments) : SpatialProp :=
  Connectives.pure (Accepts sg a) ∗ₙ
    Memory.owns resources (.bundle G (fixed sg a) (sg.tail.map a.input.get)) ∗ₙ
    api.pre (cells (bases sg a)) a.input

def exit (api : Conditions SpatialProp) (sg : Svr.Rust.Signature)
    (n : Nat) (a : Arguments) (r : Output) : SpatialProp :=
  Connectives.pure (ReturnsValue sg (fixed sg a) r) ∗ₙ
    Memory.owns resources (.bundle (Room · n) (fixed sg a) (r.observation.data.drop sg.resultWidth)) ∗ₙ
    api.post (cells (bases sg a)) a.input r.observation

def funding (effect : HeapEffect) (n : Nat) : Radium.Heap → Prop :=
  match effect.rank with
  | 0 => (Room · n)
  | k+1 => (Funds (.heap k) · n)

def spec (api : Conditions SpatialProp) (sg : Svr.Rust.Signature) (n : Nat)
    (effect : HeapEffect := .stable) : FunctionSpec :=
  ⟨sg,api.entry sg (funding effect n),api.exit sg n⟩

def traced (api : Conditions SpatialProp) (i : Image) (n : Nat) (G : Radium.Heap → Prop)
    (effect : HeapEffect := .stable) : FunctionSpec :=
  ⟨i.body.cfg.signature,api.entry i.body.cfg.signature G,fun a r =>
    Connectives.pure (Trace i a G r effect) ∗ₙ api.exit i.body.cfg.signature n a r⟩

omit m in
private theorem beginChange {h t : Radium.Heap} {f : Frame} {loans : Fields}
    {v : Values} {b : Body} (ready : Entered b v h loans f t)
    {vs : List Int} (read : loadFields h loans = some vs) :
    Changes ((Piece.auth h).join (.bundle G loans vs))
      ((Piece.auth t).join (executing t (outside f t))) := by
  refine Piece.update (Piece.valid_single.mpr rfl) (Piece.single_allows.mpr trivial) ?_
  intro c dis allowed hc
  obtain ⟨asset,rfl,admitted⟩ := Piece.admits (Memory.traverse.mp read).1.symm c allowed dis
  have free := (admitted hc).2
  have frame : Framed (· = asset) t f :=
    ready.protect (by rintro _ rfl; exact hc) (by rintro _ rfl; exact free)
  exact ⟨frame.intact _ rfl,Piece.single_allows.mpr ⟨frame.survives _ rfl,frame.free _ rfl⟩⟩

private theorem finish {E : CoPset} {r : Output} {t : Radium.Heap} {f : Frame}
    (room : Room t n) (trace : Trace i a G r effect)
    (eq : borrowed i.body f = fixed i.body.cfg.signature a)
    (retained : Retained i.body.cfg.signature (borrowed i.body f) t r.observation)
    (ptr : ReturnsValue i.body.cfg.signature (borrowed i.body f) r) :
    owns (outside f t) t [] ∗ₙ api.post (cells (bases i.body.cfg.signature a)) a.input r.observation ⊢ₙ
      twp world E (.active (.returning r [])) ((api.traced i n G effect).post a) := by
  rw [owns,ownedAccounts,BI.sep_emp.to_eq]
  rw [eq] at retained ptr
  let P := fun v : Output => Memory.owns resources
    (.bundle (Room · n) (fixed i.body.cfg.signature a)
      (v.observation.data.drop i.body.cfg.signature.resultWidth))
  have done : Memory.owns resources (executing t (outside f t)) ⊢ₙ
      twp world E (.active (.returning r [])) (fun v => Connectives.pure (v = r) ∗ₙ P v) := by
    refine twp_primitive world (· = t) rfl (fun env => current t env _) ?_ ?_
    · rintro _ rfl
      exact ⟨_,_,_,Physical.finish⟩
    · rintro _ rfl next env' forks move
      cases move with
      | compute step => cases step
      | finish =>
        refine ⟨r,rfl,rfl,?_⟩
        have good := (Piece.valid_bundle (P := (Room · n))).mpr ⟨room,retained.ready,retained.contents⟩
        refine Complete.trans (Memory.update (Piece.update good Piece.client ?_))
          (Complete.trans (basic_to_shift (E := E)) ?_)
        · intro c ok allowed hc
          have ext := Piece.single_allows.mp allowed
          cases c with
          | authority => exact False.elim ok
          | stack => exact False.elim ext
          | asset x =>
            have free : Outside (fixed i.body.cfg.signature a) x :=
              eq ▸ Outside.smaller (show Outside f.fields x from ext.2) (List.take_subset _ _)
            exact ⟨hc,(Piece.bundle_allows (Memory.traverse.mp retained.contents).1.symm).mpr free⟩
        · exact MaskedUpdate.mono (BI.sep_mono_right
            (Complete.trans BI.emp_sep.mpr (BI.sep_mono_left (BI.pure_intro rfl))))
  refine Complete.trans (BI.sep_mono_left done) (twp_post_frame world ?_)
  intro v
  refine Complete.trans BI.sep_assoc.mp (BI.pure_elim (v = r)
    (Complete.trans (BI.sep_mono_right BIAffine.drop) BI.sep_emp.mp) ?_)
  rintro rfl
  refine Complete.trans (Complete.trans (BI.sep_mono_left BIAffine.drop) BI.emp_sep.mp) ?_
  exact Complete.trans BI.emp_sep.mpr (BI.sep_mono (BI.pure_intro trace)
    (Complete.trans BI.emp_sep.mpr (BI.sep_mono_left (BI.pure_intro ptr))))

/-- The only way a user assertion enters a verified spec is through a
statement derivation on the same physical function and the same arguments. -/
structure Checked (i : Image) (api : Conditions SpatialProp) (mode : Correctness := .total)
    (effect : HeapEffect := .stable) : Prop where
  layout : WellFormed i.body
  runs : ∃ loans, validateSchedule i.body loans = .ok () ∧
    LifetimeLogic.Trace [] (acquire i.body) (roots i.body) ∧
    ∃ fee : HeapEffect, effect.covers (fee.external (objectCost i.body.cfg.objects)) ∧
    ∀ a : Arguments, Accepts i.body.cfg.signature a →
      let xs := bases i.body.cfg.signature a
      Executes loans i i.body.entry (roots i.body) xs (gather a.input i.body.cfg.signature.order)
        (api.pre (cells xs) a.input) (api.post (cells xs) a.input) (.full mode) fee

variable {mode : Correctness}

theorem Checked.tracedSpec (ok : Checked i api mode effect)
    (bound : ∀ h, G h → Funds effect h n) (enough : i.cost ≤ n) :
    Satisfies i (api.traced i n G effect) mode := by
  obtain ⟨loans,valid,initial,fee,budget,run⟩ := ok.runs
  refine ⟨rfl,?_⟩
  intro a E
  let sg := i.body.cfg.signature
  refine BI.pure_elim (Accepts sg a)
    (Complete.trans (BI.sep_mono_right BIAffine.drop) BI.sep_emp.mp) fun accepted => ?_
  refine Complete.trans (Complete.trans (BI.sep_mono_left BIAffine.drop) BI.emp_sep.mp) ?_
  let client := Piece.bundle G (fixed sg a) (sg.tail.map a.input.get)
  have enter (h : Radium.Heap) (good : Piece.Valid h client) := by
    obtain ⟨guard,live,read⟩ := Piece.valid_bundle.mp good
    have supplies : Supplies sg h (fixed sg a) a.input :=
      ⟨live,accepted.2.2.1,read,accepted.2.2.2.1⟩
    exact Memory.enterWith (bases sg a) ok.layout ((bound h guard).room.mono
      (Nat.le_trans (Nat.le_add_right _ i.reserve) enough)) supplies accepted.1
  have startEq {h f t}
      (beginExec : enterFrame i.body h (fixed sg a ++ bases sg a) a.input = some (f,t)) :
      start i h a.lent a.input = some ⟨running i i.body.entry f [],t⟩ := by
    rw [fixed,bases,List.take_append_drop] at beginExec
    simp [start,beginExec]
  refine Stage.close fun stage atStage => ?_
  refine instruction (fun h => Piece.Valid h client) rfl ?_ ?_ ?_
  · intro h
    exact Complete.trans (BI.sep_mono_right
      (Complete.trans (BI.sep_mono_right BIAffine.drop) BI.sep_emp.mp)) (Memory.lookup h _)
  · intro h good
    obtain ⟨_,_,beginExec,_⟩ := enter h good
    exact ⟨_,_,_,Physical.call (startEq beginExec)⟩
  · intro h good expr t forks move
    obtain ⟨guard,_,read⟩ := Piece.valid_bundle.mp good
    obtain ⟨f,u,beginExec,slots,ready⟩ := enter h good
    have started := startEq beginExec
    cases move with
    | call actual =>
      cases Option.some.inj (started.symm.trans actual)
      refine ⟨rfl,Complete.trans BI.sep_assoc.mpr ?_⟩
      refine Complete.trans (BI.sep_mono_left (Memory.update (beginChange ready read (G := G))))
        (Complete.trans BasicUpdate.frame_right (Complete.trans (basic_to_shift (E := E))
          (MaskedUpdate.mono (Complete.trans BI.sep_assoc.mp (BI.sep_mono_right ?_)))))
      refine Stage.advance fun child earlier => ?_
      refine before (Complete.trans (BI.sep_mono_left
        (Complete.trans BI.emp_sep.mpr
          (Complete.trans (BI.sep_mono_left (acquireAccount initial loans []))
            (Complete.trans BasicUpdate.frame_right (BasicUpdate.mono BI.sep_symm)))))
        BasicUpdate.frame_right) ?_
      have space := (bound h guard).enter enough budget ready
      refine Complete.trans (BI.sep_mono_right BI.sep_emp.mpr)
        (run a accepted f u [] [] ready.holds slots accepted.2.2.2.2 space f []
          (.initial ..) (Alaya.BI.emp inferInstance) E _ child ((Scope.full mode).down atStage earlier) ?_)
      intro r v path close _ _ result ptr
      have restored := Completed.exit close budget ready
      have trace : Trace i a G r effect := ⟨initial,h,loans,_,v,guard,valid,started,path,restored⟩
      exact Complete.trans (BI.sep_mono_right BI.sep_emp.mp)
        (Complete.trans (finish ((bound h guard).remaining restored) trace ready.borrowed result ptr)
          Stage.of_total)

theorem Checked.satisfies (ok : Checked i api mode effect) (enough : i.cost ≤ n) :
    Satisfies i (api.spec i.body.cfg.signature n effect) mode := by
  have pay : ∀ h, funding effect n h → Funds effect h n := by
    rcases effect with ⟨_|k,bound⟩
    · exact fun _ space => ⟨space,fun pos => False.elim ((Nat.lt_irrefl 0) pos)⟩
    · exact fun _ h => ⟨(show Funds (.heap k) _ _ from h).space,
        (show Funds (.heap k) _ _ from h).ids⟩
  refine (ok.tracedSpec pay enough).consequence rfl
    (fun _ => Complete.refl) ?_
  exact fun _ _ => Complete.trans (BI.sep_mono_left BIAffine.drop) BI.emp_sep.mp

end Conditions
run_meta Alaya.Language.audit [``Conditions.Checked.satisfies, ``Conditions.Checked.tracedSpec]
end Svr.Logic.Spatial
