import Svr.Logic.Program.Rules
import Alaya.BI.Logic

/-! The public interface is a pair of Noel assertions. Clients
can quantify over private ghost state, abstract predicates and
invariants in any model that implements the Rust roles. -/
namespace Svr.Logic.Spatial
open Svr.Semantics.Boundary
open Svr.Semantics (Image)
open Noel Jingle.Std Connectives
open scoped Noel.Logic

variable [m : Model]

structure FunctionSpec where
  signature : Svr.Rust.Signature
  pre : Arguments → SpatialProp
  post : Arguments → Output → SpatialProp

structure Satisfies (i : Image) (spec : FunctionSpec) : Prop where
  signature : i.body.cfg.signature = spec.signature
  call : ∀ args E, spec.pre args ⊢ₙ twp world E (.call i args) (spec.post args)

def FunctionSpec.frame (s : FunctionSpec) (R : Arguments → SpatialProp) : FunctionSpec :=
  { s with pre := fun a => s.pre a ∗ₙ R a, post := fun a r => s.post a r ∗ₙ R a }

variable {i j : Image} {s t : FunctionSpec} {E : CoPset} {a : Arguments}
  {Q : Output → SpatialProp}

/-- Every checked function specification supports the same contextual
cut, including custom predicates and result-dependent continuations. -/
theorem Satisfies.applySpec (h : Satisfies i s) (args : Arguments) (E : CoPset) :
    Alaya.BI.satisfies inferInstance (s.pre args) (s.post args)
      (twp world E (.call i args)) := by
  intro r k next
  refine Complete.trans (Alaya.BI.prepare (q := s.post args) (r := r)
    (p := s.pre args) (k := k) Complete.refl next) ?_
  exact Complete.trans (BI.sep_mono_left (h.call args E)) (twp_wand world)

theorem Satisfies.frame (h : Satisfies i s) (R : Arguments → SpatialProp) :
    Satisfies i (s.frame R) :=
  ⟨h.signature,fun args E => Alaya.BI.applySpec inferInstance (s.pre args) (s.post args)
    (twp world E (.call i args)) (R args) _ (h.applySpec args E) (fun _ => Complete.refl)⟩

theorem Satisfies.consequence (h : Satisfies i s)
    (same : s.signature = t.signature) (pre : ∀ a, t.pre a ⊢ₙ s.pre a)
    (post : ∀ a r, s.post a r ⊢ₙ t.post a r) : Satisfies i t :=
  ⟨h.signature.trans same,fun args _ =>
    Complete.trans (pre args) (Complete.trans (h.call args _) (mono (post args)))⟩

theorem sequence {P : SpatialProp} {e : Expr} {k : Output → Expr} {R : Output → SpatialProp}
    (first : P ⊢ₙ twp world E e R)
    (next : ∀ r, R r ⊢ₙ twp world E (k r) Q) :
    P ⊢ₙ twp world E (.seq e k) Q := by
  refine Complete.trans BI.sep_emp.mpr (Complete.trans (BI.sep_mono first ?_)
    (twp_seq_cut world (k := k)))
  exact BI.forall_intro fun r => BI.wand_intro (Complete.trans BI.emp_sep.mp (next r))

/-- The second function runs in the heap left by the first. A client
only has to establish the next assertion and pass on the result. -/
theorem Satisfies.sequence (one : Satisfies i s) (two : Satisfies j t)
    (args : Output → Arguments) (link : ∀ r, s.post a r ⊢ₙ t.pre (args r))
    (done : ∀ r v, t.post (args r) v ⊢ₙ Q v) :
    s.pre a ⊢ₙ twp world E (.seq (.call i a) fun r => .call j (args r)) Q :=
  Spatial.sequence (one.call a _) fun r =>
    Complete.trans (link r) (Complete.trans (two.call (args r) _) (mono (done r)))

end Svr.Logic.Spatial
