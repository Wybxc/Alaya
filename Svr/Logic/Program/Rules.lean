import Svr.Logic.Program.World

/-! Noel's `twp` for one instruction and its continuation. Every step must
provide progress from the authoritative heap, update ownership for every
possible physical successor, and establish `twp` at that successor. -/
namespace Svr.Logic.Spatial
open Svr.Semantics.Boundary
open Svr.Semantics (Machine Step)
open Noel Ghost Jingle.Std Connectives MaskedUpdate
open scoped Noel.Logic

section
variable [m : Model] {E : CoPset} {Q : Values → SpatialProp}

theorem mono {e : Expr} {P : Values → SpatialProp} (f : ∀ v, P v ⊢ₙ Q v) :
    twp world E e P ⊢ₙ twp world E e Q :=
  Complete.trans BI.sep_emp.mpr (twp_post_frame world fun v => Complete.trans BI.sep_emp.mp (f v))

theorem before {P R : SpatialProp} {e : Expr}
    (update : P ⊢ₙ BasicUpdate.upd R) (next : R ⊢ₙ twp world E e Q) :
    P ⊢ₙ twp world E e Q :=
  Complete.trans update (Complete.trans (BasicUpdate.mono next)
    (Complete.trans basic_to_shift (fupd_twp world)))

/-- Non-forking Rust instructions may continue with a non-value. -/
theorem instruction {e : Expr} {R : SpatialProp} (G : Env → Prop)
    (nonvalue : toVal e = none)
    (guard : ∀ env, world.state env ∗ₙ R ⊢ₙ Connectives.pure (G env))
    (progress : ∀ env, G env → lang.Reducible e env)
    (result : ∀ env, G env → ∀ t env' fs, Physical backing e env t env' fs →
      fs = [] ∧ (world.state env ∗ₙ R ⊢ₙ shift E E (world.state env' ∗ₙ twp world E t Q))) :
    R ⊢ₙ twp world E e Q := by
  refine Complete.trans ?_ (twp_unfold world E e Q).mpr
  change lang.toVal e = none at nonvalue
  simp only [stepWP,nonvalue]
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

/-- The running heap is read from the Noel state. The framed resource
may describe a suspended caller or another independent client. -/
theorem compute {c d : Machine} {es} (a : Arena) (step : Step c es d) (F : SpatialProp)
    (next : own a.key (a.active d.heap) ∗ₙ F ⊢ₙ twp world E (.active a d.config) Q) :
    own a.key (a.active c.heap) ∗ₙ F ⊢ₙ twp world E (.active a c.config) Q := by
  obtain ⟨c,h⟩ := c
  refine instruction (fun env => env.lookup a.key.allocation = some (a.active h)) rfl ?_ ?_ ?_
  · intro env
    exact Complete.trans (BI.sep_mono_right
      (Complete.trans (BI.sep_mono_right BIAffine.drop) BI.sep_emp.mp)) (Heap.lookup heapName env _ _ _)
  · intro env ok
    exact ⟨_,_,_,Physical.compute ok step⟩
  · intro env ok t env' fs move
    cases move with
    | compute seen transition =>
      have eq := Option.some.inj (ok.symm.trans seen)
      cases eq
      obtain rfl := (Svr.Semantics.deterministic step transition).2
      refine ⟨rfl,Complete.trans BI.sep_assoc.mpr ?_⟩
      refine Complete.trans (BI.sep_mono_left (Heap.store heapName ok (a.active d.heap)))
        (Complete.trans BasicUpdate.frame_right (Complete.trans (basic_to_shift (E := E)) ?_))
      exact MaskedUpdate.mono (Complete.trans BI.sep_assoc.mp (BI.sep_mono_right next))
    | finish => contradiction

end

abbrev Outcome := Machine → Accounts → Prop

/-- An open code fragment. The continuation is arbitrary, including
its mask, model and postcondition. It receives the updated resources
and the audit record as evidence of the steps that delivered them. -/
structure Triple (c : Machine) (gs : Accounts) (post : Outcome) : Prop where
  prove : ∀ [_m : Model] (a : Arena) (E : CoPset) (Q : Values → SpatialProp),
    (∀ d hs, post d hs → Audited c gs d hs →
      owns a d.heap hs ⊢ₙ twp world E (.active a d.config) Q) →
    owns a c.heap gs ⊢ₙ twp world E (.active a c.config) Q

namespace Triple
variable {c d : Machine} {gs hs : Accounts} {P Q : Outcome}

theorem done (ok : P c gs) : Triple c gs P :=
  ⟨fun [_] _ _ _ k => k c gs ok (.refl _ _)⟩

theorem bind (p : Triple c gs P) (next : ∀ d hs, P d hs → Triple d hs Q) :
    Triple c gs Q := by
  constructor
  intro m a E Φ kont
  refine p.prove a E Φ ?_
  intro d hs h trace
  exact (next d hs h).prove a E Φ fun t js out rest => kont t js out (trace.trans rest)

theorem mono (p : Triple c gs P) (f : ∀ d hs, P d hs → Q d hs) :
    Triple c gs Q := p.bind fun d hs ok => done (f d hs ok)

/-- The lifetime transition and physical instruction are necessary
premises of the same rule. No complete execution is assumed. -/
theorem step {es} (action : Step c es d) (allowed : Authorized c gs es d hs)
    (next : Triple d hs Q) : Triple c gs Q := by
  constructor
  intro m a E Φ kont
  refine before (Complete.trans BI.sep_symm (Complete.trans (BI.sep_mono_left allowed.update)
    (Complete.trans BasicUpdate.frame_right (BasicUpdate.mono BI.sep_symm)))) ?_
  refine compute a action (ownedAccounts resources hs) ?_
  exact next.prove a E Φ fun t js out rest => kont t js out (.cons action allowed rest)

end Triple
end Svr.Logic.Spatial
