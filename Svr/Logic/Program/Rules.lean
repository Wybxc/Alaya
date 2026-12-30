import Svr.Logic.Program.World

/-! Noel's `twp` for one instruction and its continuation. Every step must
provide progress from the authoritative heap, update ownership for every
possible physical successor, and establish `twp` at that successor. -/
namespace Svr.Logic.Spatial
open Svr.Semantics.Boundary
open Svr.Semantics (Machine Step)
open Noel Ghost Jingle.Std Connectives MaskedUpdate
open scoped Noel.Logic
open Memory (Footprint Intact Piece Claim Asset)

section
variable [m : Model] {E : CoPset} {Q : Output → SpatialProp}

theorem mono {e : Expr} {P : Output → SpatialProp} (f : ∀ v, P v ⊢ₙ Q v) :
    twp world E e P ⊢ₙ twp world E e Q :=
  Complete.trans BI.sep_emp.mpr (twp_post_frame world fun v => Complete.trans BI.sep_emp.mp (f v))

theorem before {P R : SpatialProp} {e : Expr}
    (update : P ⊢ₙ BasicUpdate.upd R) (next : R ⊢ₙ twp world E e Q) :
    P ⊢ₙ twp world E e Q :=
  Complete.trans update (Complete.trans (BasicUpdate.mono next)
    (Complete.trans basic_to_shift (fupd_twp world)))

/-- Non-forking Rust instructions may continue with a non-value. -/
theorem instruction {e : Expr} {R : SpatialProp} (G : Svr.Semantics.Radium.Heap → Prop)
    (nonvalue : toVal e = none)
    (guard : ∀ env, world.state env ∗ₙ R ⊢ₙ Connectives.pure (G env))
    (progress : ∀ env, G env → lang.Reducible e env)
    (result : ∀ env, G env → ∀ t env' fs, Physical e env t env' fs →
      fs = [] ∧ (world.state env ∗ₙ R ⊢ₙ shift E E (world.state env' ∗ₙ twp world E t Q))) :
    R ⊢ₙ twp world E e Q := by
  refine Complete.trans ?_ (twp_unfold world E e Q).mpr
  simp only [stepWP,lang,nonvalue]
  refine BI.forall_intro fun env => BI.wand_intro (Complete.trans BI.sep_symm ?_)
  refine Complete.trans (BI.and_intro Complete.refl (guard env))
    (BI.imp_elim (BI.pure_imp_intro fun hs => ?_))
  refine Complete.trans (BI.fupd_reserve (LawfulSet.empty_subset (s := E))) (MaskedUpdate.mono ?_)
  refine BI.and_intro (BI.pure_intro (progress env hs)) ?_
  refine BI.forall_intro fun t => BI.forall_intro fun env' => BI.forall_intro fun fs =>
    BI.pure_imp_intro fun h => ?_
  obtain ⟨rfl, update⟩ := result env hs t env' fs h
  refine Complete.trans frame_right (Complete.trans (MaskedUpdate.mono
    (Complete.trans BI.emp_sep.mp update)) (Complete.trans MaskedUpdate.trans ?_))
  exact MaskedUpdate.mono (BI.sep_mono_right BI.sep_emp.mpr)

/-- Frame-preserving change of the physical interpretation. Disjoint
memory is an arbitrary set of independently owned regions and headers. -/
theorem enterStep {h t : Svr.Semantics.Radium.Heap} {F : Footprint} {p : Piece}
    (control : ∀ claim, p.allows claim → claim.apart (.authority h) →
      ∃ a, claim = .asset a ∧ (a.holds h → F a))
    (safe : Intact F t) :
    world.state h ∗ₙ Memory.owns resources p ⊢ₙ
      BasicUpdate.upd (world.state t ∗ₙ Memory.owns resources (executing t F)) := by
  refine Memory.update (Piece.update (Piece.valid_single.mpr rfl)
    (Piece.single_allows.mpr trivial) ?_)
  intro c ok allow value
  obtain ⟨a,rfl,admitted⟩ := control c allow ok
  have ha := admitted value
  exact ⟨safe a ha,Piece.single_allows.mpr ha⟩

theorem current (h t : Svr.Semantics.Radium.Heap) (F : Footprint) :
    world.state t ∗ₙ Memory.owns resources (executing h F) ⊢ₙ Connectives.pure (t = h) :=
  Complete.trans (Memory.lookup t _) (BI.pure_mono Piece.valid_single.mp)

/-- The physical successor determines the update. A proof may own an
extra piece (for instance one mutable cell) for just this instruction. -/
theorem computeOwned {c d : Machine} {es} {p q : Piece} (step : Step c es d)
    (pin : ∀ h, Piece.Valid h p → h = c.heap)
    (change : world.state c.heap ∗ₙ Memory.owns resources p ⊢ₙ
      BasicUpdate.upd (world.state d.heap ∗ₙ Memory.owns resources q))
    (R : SpatialProp)
    (next : Memory.owns resources q ∗ₙ R ⊢ₙ twp world E (.active d.config) Q) :
    Memory.owns resources p ∗ₙ R ⊢ₙ twp world E (.active c.config) Q := by
  obtain ⟨c,h⟩ := c
  refine instruction (· = h) rfl ?_ ?_ ?_
  · intro t
    exact Complete.trans (BI.sep_mono_right
      (Complete.trans (BI.sep_mono_right BIAffine.drop) BI.sep_emp.mp)) (Complete.trans
        (Memory.lookup t _) (BI.pure_mono (pin t)))
  · rintro _ rfl
    exact ⟨_,_,_,Physical.compute step⟩
  · rintro _ rfl t env' fs move
    cases move with
    | compute transition =>
      obtain rfl := (Svr.Semantics.deterministic step transition).2
      refine ⟨rfl,Complete.trans BI.sep_assoc.mpr ?_⟩
      refine Complete.trans (BI.sep_mono_left change)
        (Complete.trans BasicUpdate.frame_right (Complete.trans (basic_to_shift (E := E)) ?_))
      exact MaskedUpdate.mono (Complete.trans BI.sep_assoc.mp (BI.sep_mono_right next))
    | finish => contradiction

theorem compute {c d : Machine} {es} {F : Footprint} (step : Step c es d)
    (safe : Intact F d.heap) (R : SpatialProp)
    (next : Memory.owns resources (executing d.heap F) ∗ₙ R ⊢ₙ twp world E (.active d.config) Q) :
    Memory.owns resources (executing c.heap F) ∗ₙ R ⊢ₙ twp world E (.active c.config) Q := by
  refine computeOwned step (fun _ => Piece.valid_single.mp) (enterStep ?_ safe) R next
  intro c admitted ok
  have allow := Piece.single_allows.mp admitted
  cases c with
  | authority => exact False.elim ok
  | stack => exact False.elim allow
  | asset a => exact ⟨a,rfl,fun _ => allow⟩

/-- Heap ownership and the independent stack of lifetime accounts are
threaded through the same actual MIR step. -/
theorem authorizedStep {c d : Machine} {gs hs : Accounts} {es} {p q : Piece}
    (step : Step c es d) (allowed : Authorized c gs es d hs)
    (pin : ∀ h, Piece.Valid h p → h = c.heap)
    (change : Changes ((Piece.auth c.heap).join p) ((Piece.auth d.heap).join q))
    (R : SpatialProp)
    (next : (Memory.owns resources q ∗ₙ ownedAccounts resources hs) ∗ₙ R ⊢ₙ
      twp world E (.active d.config) Q) :
    (Memory.owns resources p ∗ₙ ownedAccounts resources gs) ∗ₙ R ⊢ₙ
      twp world E (.active c.config) Q := by
  have update : Memory.owns resources p ∗ₙ ownedAccounts resources gs ⊢ₙ
      BasicUpdate.upd (Memory.owns resources p ∗ₙ ownedAccounts resources hs) :=
    Complete.trans BI.sep_symm (Complete.trans (BI.sep_mono_left allowed.update)
      (Complete.trans BasicUpdate.frame_right (BasicUpdate.mono BI.sep_symm)))
  refine before (Complete.trans (BI.sep_mono_left update) BasicUpdate.frame_right) ?_
  refine Complete.trans BI.sep_assoc.mp (computeOwned step pin (Memory.update change) _ ?_)
  exact Complete.trans BI.sep_assoc.mpr next

end

abbrev Outcome := Machine → Accounts → Prop

/-- Assertions are interpreted in the running client's model. -/
abbrev Resources := (m : Model) → @SpatialProp m
abbrev Assertion := Machine → Accounts → Resources

def guardAt (F : Footprint) : Assertion := fun c gs m => @owns m F c.heap gs

/-- The continuation of an open fragment sees the original linear frame R,
the updated resources and an audit of each step. R is quantified inside the
model, so it may include assertions from a client's ghost signature. -/
structure Fragment (c : Machine) (gs : Accounts) (input : Resources)
    (post : Outcome) (output : Assertion) : Prop where
  run : ∀ [_m : Model] (E : CoPset) (Q : Output → SpatialProp) (R : SpatialProp),
    (∀ d hs, post d hs → Audited c gs d hs →
      output d hs _m ∗ₙ R ⊢ₙ twp world E (.active d.config) Q) →
    input _m ∗ₙ R ⊢ₙ twp world E (.active c.config) Q

/-- The usual instruction boundary puts all private fields in the execution
guard. A specification may instead expose them in its own assertion. -/
abbrev Triple (F : Footprint) (c : Machine) (gs : Accounts) (post : Outcome) :=
  Fragment c gs (guardAt F c gs) post (guardAt F)

namespace Fragment
variable {c : Machine} {gs : Accounts} {A B : Resources} {P Q : Outcome} {I J : Assertion}

theorem enter (rule : ∀ m, A m ⊢ₙ BasicUpdate.upd (B m))
    (run : Fragment c gs B P I) : Fragment c gs A P I := by
  constructor
  intro m E Φ R next
  exact before (Complete.trans (BI.sep_mono_left (rule m)) BasicUpdate.frame_right)
    (run.run E Φ R next)

theorem bind (p : Fragment c gs A P I)
    (next : ∀ d hs, P d hs → Fragment d hs (I d hs) Q J) :
    Fragment c gs A Q J := by
  constructor
  intro m E Φ R kont
  refine p.run E Φ R ?_
  intro d hs h trace
  exact (next d hs h).run E Φ R fun t js out rest => kont t js out (trace.trans rest)

theorem mono (run : Fragment c gs A P I) (f : ∀ d hs, P d hs → Q d hs) :
    Fragment c gs A Q I :=
  ⟨fun [_] E Φ R k => run.run E Φ R fun d hs h => k d hs (f d hs h)⟩

end Fragment

namespace Triple
variable {F : Footprint} {c d : Machine} {gs hs : Accounts} {P Q : Outcome}

theorem prove (p : Triple F c gs P) [Model] (E : CoPset) (Φ : Output → SpatialProp)
    (cont : ∀ d hs, P d hs → Audited c gs d hs →
      owns F d.heap hs ⊢ₙ twp world E (.active d.config) Φ) :
    owns F c.heap gs ⊢ₙ twp world E (.active c.config) Φ :=
  Complete.trans BI.sep_emp.mpr (p.run E Φ emp fun d hs ok trace =>
    Complete.trans BI.sep_emp.mp (cont d hs ok trace))

theorem done (ok : P c gs) : Triple F c gs P :=
  ⟨fun [_] _ _ _ k => k c gs ok (.refl _ _)⟩

theorem bind (p : Triple F c gs P) (next : ∀ d hs, P d hs → Triple F d hs Q) :
    Triple F c gs Q := Fragment.bind p next

theorem mono (p : Triple F c gs P) (f : ∀ d hs, P d hs → Q d hs) :
    Triple F c gs Q := Fragment.mono p f

/-- The lifetime transition and physical instruction are necessary
premises of the same rule. No complete execution is assumed. -/
theorem step {es} (action : Step c es d) (allowed : Authorized c gs es d hs)
    (safe : Intact F d.heap) (next : Triple F d hs Q) : Triple F c gs Q := by
  constructor
  intro m E Φ R kont
  have update : owns F c.heap gs ⊢ₙ BasicUpdate.upd (owns F c.heap hs) :=
    Complete.trans BI.sep_symm (Complete.trans (BI.sep_mono_left allowed.update)
      (Complete.trans BasicUpdate.frame_right (BasicUpdate.mono BI.sep_symm)))
  refine before (Complete.trans (BI.sep_mono_left update) BasicUpdate.frame_right) ?_
  refine Complete.trans BI.sep_assoc.mp (compute action safe (ownedAccounts resources hs ∗ₙ R) ?_)
  refine Complete.trans BI.sep_assoc.mpr ?_
  exact next.run E Φ R fun t js out rest => kont t js out (.cons action allowed rest)

end Triple
end Svr.Logic.Spatial
