import Svr.Logic.Program.Rules
import Alaya.BI.Logic

/-! The public interface is a pair of Noel assertions. Clients
can quantify over private ghost state, abstract predicates and
invariants in any model that implements the Rust roles. -/
namespace Svr.Logic.Spatial
open Svr.Semantics.Boundary Svr.Spec
open Svr.Semantics (Image)
open Noel Jingle.Std Connectives
open scoped Noel.Logic

variable [m : Model]

structure FunctionSpec where
  signature : Svr.Rust.Signature
  pre : Arguments → SpatialProp
  post : Arguments → Output → SpatialProp

structure Satisfies (i : Image) (spec : FunctionSpec) (mode : Correctness := .total) : Prop where
  signature : i.body.cfg.signature = spec.signature
  call : ∀ args E, spec.pre args ⊢ₙ programWP mode E (.call i args) (spec.post args)

def FunctionSpec.frame (s : FunctionSpec) (R : Arguments → SpatialProp) : FunctionSpec :=
  { s with pre := fun a => s.pre a ∗ₙ R a, post := fun a r => s.post a r ∗ₙ R a }

variable {mode : Correctness} {i j : Image} {s t : FunctionSpec} {E : CoPset} {a : Arguments}
  {Q : Output → SpatialProp}

theorem Satisfies.weaken {requested : Correctness} (h : Satisfies i s mode)
    (le : mode.covers requested) : Satisfies i s requested :=
  ⟨h.signature,fun args E => Complete.trans (h.call args E) (programWP.weaken le _ _ _)⟩

theorem Satisfies.partialCorrect (h : Satisfies i s mode) : Satisfies i s .partial :=
  h.weaken (.inl rfl)

/-- Expose the native Noel connective to proof-mode tactics. -/
theorem Satisfies.callPartial (h : Satisfies i s mode) (args : Arguments) (E : CoPset) :
    s.pre args ⊢ₙ wp world E (.call i args) (s.post args) :=
  h.partialCorrect.call args E

theorem Satisfies.callTotal (h : Satisfies i s .total) (args : Arguments) (E : CoPset) :
    s.pre args ⊢ₙ twp world E (.call i args) (s.post args) :=
  h.call args E

theorem programWP.mono {e : Expr} {P : Output → SpatialProp} (f : ∀ v, P v ⊢ₙ Q v) :
    programWP mode E e P ⊢ₙ programWP mode E e Q := by
  cases mode with
  | total => exact Spatial.mono f
  | «partial» =>
    exact Complete.trans BI.sep_emp.mpr (wp_post_frame world fun v => Complete.trans BI.sep_emp.mp (f v))

theorem programWP.frame {e : Expr} {P : Output → SpatialProp} (R : SpatialProp) :
    programWP mode E e P ∗ₙ R ⊢ₙ programWP mode E e (fun r => P r ∗ₙ R) := by
  cases mode with
  | total => exact twp_frame world R
  | «partial» => exact wp_frame world R

/-- Every checked function specification supports the same contextual
cut, including custom predicates and result-dependent continuations. -/
theorem Satisfies.applySpec (h : Satisfies i s mode) (args : Arguments) (E : CoPset) :
    Alaya.BI.satisfies inferInstance (s.pre args) (s.post args)
      (programWP mode E (.call i args)) := by
  intro r k next
  refine Complete.trans (Alaya.BI.prepare (q := s.post args) (r := r)
    (p := s.pre args) (k := k) Complete.refl next) ?_
  refine Complete.trans (BI.sep_mono_left (h.call args E)) ?_
  cases mode with
  | total => exact twp_wand world
  | «partial» => exact wp_wand world

theorem Satisfies.frame (h : Satisfies i s mode) (R : Arguments → SpatialProp) :
    Satisfies i (s.frame R) mode :=
  ⟨h.signature,fun args E => Alaya.BI.applySpec inferInstance (s.pre args) (s.post args)
    (programWP mode E (.call i args)) (R args) _ (h.applySpec args E) (fun _ => Complete.refl)⟩

theorem Satisfies.consequence (h : Satisfies i s mode)
    (same : s.signature = t.signature) (pre : ∀ a, t.pre a ⊢ₙ s.pre a)
    (post : ∀ a r, s.post a r ⊢ₙ t.post a r) : Satisfies i t mode :=
  ⟨h.signature.trans same,fun args _ =>
    Complete.trans (pre args) (Complete.trans (h.call args _) (programWP.mono (post args)))⟩

theorem sequence {P : SpatialProp} {e : Expr} {k : Output → Expr} {R : Output → SpatialProp}
    (first : P ⊢ₙ programWP mode E e R)
    (next : ∀ r, R r ⊢ₙ programWP mode E (k r) Q) :
    P ⊢ₙ programWP mode E (.seq e k) Q := by
  have cut : programWP mode E e R ∗ₙ
      (all fun v => R v -∗ₙ programWP mode E (k v) Q) ⊢ₙ
      programWP mode E (.seq e k) Q := by
    cases mode with
    | total => exact twp_seq_cut world (k := k)
    | «partial» => exact wp_seq_cut world (k := k)
  refine Complete.trans BI.sep_emp.mpr (Complete.trans (BI.sep_mono first ?_) cut)
  exact BI.forall_intro fun r => BI.wand_intro (Complete.trans BI.emp_sep.mp (next r))

/-- The second function runs in the heap left by the first. A client
only has to establish the next assertion and pass on the result. -/
theorem Satisfies.sequence (one : Satisfies i s mode) (two : Satisfies j t mode)
    (args : Output → Arguments) (link : ∀ r, s.post a r ⊢ₙ t.pre (args r))
    (done : ∀ r v, t.post (args r) v ⊢ₙ Q v) :
    s.pre a ⊢ₙ programWP mode E (.seq (.call i a) fun r => .call j (args r)) Q :=
  Spatial.sequence (one.call a _) fun r =>
    Complete.trans (link r) (Complete.trans (two.call (args r) _) (programWP.mono (done r)))

end Svr.Logic.Spatial
