import Svr.Logic.Program.Adequacy
import Svr.Semantics.ABI

/-! A fuel bound is an observation limit. For every limit, Noel's progress
rule excludes a fault. Its result rule supplies the audited execution if
the observation reached a return. Neither rule requires termination. -/
namespace Svr.Logic
open Svr.Semantics Svr.Spec
namespace Spatial

private theorem activeResult {e : Boundary.Expr} {h : Radium.Heap} {φ : Output → Prop}
    (safe : lang.Safe e h φ) (fuel : Nat) (m : Machine)
    (reach : lang.Reach [e] h [.active m.config] m.heap) :
    run fuel m = .timeout ∨ ∃ r, run fuel m = .returned r.observation ∧ φ r := by
  induction fuel generalizing m with
  | zero =>
    rcases m with ⟨c,t⟩
    cases c with
    | running => exact .inl rfl
    | returning r stack =>
      cases stack with
      | cons => exact .inl rfl
      | nil =>
        have fin : lang.PoolStep [.active (.returning r [])] t [.value r] t :=
          Noel.Language.PoolStep.schedule [] [] Boundary.Physical.finish
        exact .inr ⟨r,rfl,safe.result (.more reach fin) rfl⟩
  | succ fuel ih =>
    rcases m with ⟨c,t⟩
    rcases safe.progress reach (.active c) (by simp) with ⟨_,eq⟩ | ⟨_,_,_,step⟩
    · contradiction
    change Boundary.Physical (.active c) t _ _ _ at step
    cases step with
    | compute next =>
      rw [run_step next]
      exact ih _ (.more reach (Noel.Language.PoolStep.schedule [] [] (.compute next)))
    | finish =>
      exact .inr ⟨_,rfl,safe.result (.more reach
        (Noel.Language.PoolStep.schedule [] [] .finish)) rfl⟩

variable {image : Image} {api : PublicSpec}

/-- The same progress statement applies in a compatible caller heap,
including the caller's frame. -/
theorem Safe.runIn (s : Safe image api) (a : Boundary.Arguments)
    (pre : api.contract.pre a.input) (h : Radium.Heap) (ok : Compatible image a h) (fuel : Nat) :
    (image.runIn fuel h a.lent a.input).1 = .timeout ∨
      ∃ r, (image.runIn fuel h a.lent a.input).1 = .returned r.observation ∧
        ReturnedCorrectly image api a h r := by
  have safe := s a pre h ok
  rcases safe.progress .refl (.call image a) (by simp) with ⟨_,eq⟩ | ⟨_,_,_,step⟩
  · contradiction
  change Boundary.Physical (.call image a) h _ _ _ at step
  cases step with
  | call start =>
    simp only [Image.runIn,start]
    exact activeResult safe fuel _ (.more .refl
      (Noel.Language.PoolStep.schedule [] [] (.call start)))

end Spatial
open Spatial

/-- Fuel exhaustion has no logical content. Every observed return is a
real execution with a trace of authorized steps and the promised result. -/
def RunsSafely (i : Image) (api : PublicSpec) : Prop :=
  ∀ s, api.contract.pre s → ∀ fuel, i.run fuel s = .timeout ∨
    ∃ r, i.run fuel s = .returned r ∧ Execution i s r ∧ api.contract.post s r

def RunsBytesSafely (i : Image) (api : PublicSpec) : Prop :=
  ∀ input xs, decodeABI api.signature.inputs input = some xs →
    api.contract.pre (ofFields xs) → ∀ fuel, i.runBytes fuel input = .timeout ∨
    ∃ r output, i.runBytes fuel input = .returned output ∧
      Execution i (ofFields xs) r ∧ api.contract.post (ofFields xs) r ∧
      decodeABI api.signature.outputs output = some (snapshot r 0 api.signature.outputs.length)

variable {image : Image} {api : PublicSpec}

theorem runsSafely (s : Safe image api) (frame : FrameTheorem image api) :
    RunsSafely image api := by
  intro x pre fuel
  obtain ⟨o,startup,ok⟩ := frame.prepare x pre
  have same : image.run fuel x = (image.runIn fuel o.heap o.fields x).1 := by
    simp only [Image.run,Image.launch,startup,Option.bind_eq_bind,Option.bind_some, Image.runIn]
    split <;> rfl
  rw [same]
  rcases s.runIn ⟨x,o.fields⟩ pre _ ok fuel with timeout | ⟨r,ret,⟨initial,h,loans,m,final,eq,checked,start,trace,_⟩,post,_⟩
  · exact .inl timeout
  subst h
  change Svr.Semantics.start image o.heap o.fields x = some m at start
  exact .inr ⟨r.observation,ret,⟨initial,loans,m,final,r.pointer,checked,
    by simp [Image.launch,startup,start],trace⟩,post⟩

theorem Provides.runsBytesSafely (p : Provides image api) (runs : RunsSafely image api) :
    RunsBytesSafely image api := by
  intro input xs decoded pre fuel
  rcases runs _ pre fuel with timeout | ⟨r,ret,exec,post⟩
  · exact .inl (by simp only [Image.runBytes,p.signature,decoded,timeout])
  exact .inr ⟨r,encodeABI api.signature.outputs r,
    by simp only [Image.runBytes,p.signature,decoded,ret],
    exec,post,decode_encodeABI p.outputs post.1⟩

run_meta Alaya.Language.audit [``Safe.runIn, ``runsSafely, ``Provides.runsBytesSafely]

end Svr.Logic
